import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Coelestis.ClassicalMechanics.Kepler

/-!
# CM-12 · Rutherford scattering cross section for a repulsive Coulomb potential (proof)

**Theory.** A particle of mass `m` with energy `E > 0` comes in from infinity along a straight line
at perpendicular distance `b` (the impact parameter) from a fixed centre that repels it with the
Coulomb force `k r̂ / r²`, `k > 0` (for an α particle on a nucleus, `k = Z₁Z₂e²/(4πε₀)`). Its orbit is
one branch of a hyperbola with the centre at the outer focus, and the particle leaves along the
other asymptote, deflected by the scattering angle `θ`. Rutherford (1911) showed that
`tan(θ/2) = k / (2Eb)`, i.e. `b(θ) = (k/2E) cot(θ/2)`, and that the classical differential cross
section `dσ/dΩ = (b / sin θ) |db/dθ|` equals `(k/4E)² / sin⁴(θ/2)`.

**Setting and what is derived.** Real numbers only; everything is plane geometry and one-variable
calculus. The chain proved here is:
1. *Eccentricity from the impact parameter* (`coulombEccentricity_of_impactParameter`). The
   eccentricity of a Kepler/Coulomb orbit is `e = √(1 + 2EL²/(mk²))` (the energy relation of CM-01,
   proposition CM-01.10, written for either sign of `k` since only `k²` enters). With asymptotic
   speed `v`, `E = mv²/2` and angular momentum `L = mvb`, this is `e = √(1 + (2Eb/k)²)`.
2. *The repulsive branch and its asymptote* (`repulsiveOrbit_asymptote`). For `k > 0` the orbit in
   polar form about the force centre is `r(φ) = p / (e cos φ − 1)` with `p = L²/(mk) > 0`, `e > 1`,
   `φ` measured from the periapsis direction. On the principal branch `|φ| < φ∞`, where
   `φ∞ = arccos(1/e)`, it is positive and `r → ∞` as `φ → φ∞` from below.
3. *Deflection angle* (`tan_half_deflectionAngle`). The incoming and outgoing asymptotes are at
   `φ = ∓φ∞`, so the velocity turns by `θ = π − 2φ∞` (`deflectionAngle`); then `0 < θ < π` and
   `tan(θ/2) = k/(2Eb)`.
4. *b(θ) and its inverse* (`impactParameter_deflectionAngle`, `deflectionAngle_impactParameter`):
   `b = (k/2E) cot(θ/2)` is a bijection between `b > 0` and `θ ∈ (0, π)`.
5. *Derivative* (`hasDerivAt_impactParameter`): `db/dθ = −(k/4E) / sin²(θ/2)` on `(0, π)`.
6. *Rutherford cross section* (`rutherford_crossSection`): with `dσ/dΩ` defined for an impact
   parameter function `b` as `(b(θ)/sin θ) |b'(θ)|` (`differentialCrossSection`, the number of
   particles per unit solid angle for a uniform azimuthally symmetric beam of unit flux), it equals
   `(k/(4E))² / sin⁴(θ/2)`.

7. *The repulsive orbit from Newton's equation* (`repulsive_eccentricity_of_state`,
   `repulsive_orbit_of_state`, `repulsive_orbit_of_motion`, last section, which imports CM-01
   `Kepler`). The Laplace–Runge–Lenz vector `A` and the angular momentum `L` of CM-01 are conserved
   for either sign of the force constant, and `r · A = |L|² + mκ|r|` for `k = −κ`. Hence, with `φ`
   the angle from `A` to `r`, `e cos φ − 1 > 0` and `|r| = p/(e cos φ − 1)` at every time, with
   `p = |L|²/(mκ)` and `e = |A|/(mκ) = √(1 + 2EL²/(mκ²))`.

**Assumptions** (explicit hypotheses): `k > 0` (repulsive), `E > 0` (unbound), `b > 0`, and
`0 < θ < π` where the cross section is evaluated.

**Not derived here, and not covered.** Steps 2–3 start from the polar orbit equation and from the
eccentricity–energy relation as given geometry. Step 7 derives both from Newton's equation
`m r̈ = κ r/|r|³` (CM-01's `IsKeplerMotion` with force constant `k = −κ`) for trajectories with
nonzero angular momentum. Still not derived: that the incoming and outgoing velocity directions are
the asymptotes `φ = ∓φ∞` (the limits of the trajectory as `t → ±∞`), so the deflection angle of
step 3 remains the angle between the asymptotes by definition, and existence of solutions. Also not covered: the attractive Coulomb
case (same formula), the two-body reduction and the centre-of-mass to laboratory frame conversion,
screening, the total cross section (divergent), relativistic and quantum corrections (the quantum
Born and exact Coulomb results happen to coincide with this formula), and the actual counting
argument behind `dσ/dΩ` (it is taken as the definition).

**Proof sketch.** With `x = 2Eb/k` and `e = √(1 + x²)`, `cos φ∞ = 1/e` and `sin φ∞ = x/e`, so
`tan(θ/2) = tan(π/2 − φ∞) = cos φ∞ / sin φ∞ = 1/x`. Conversely `1 + cot²(θ/2) = 1/sin²(θ/2)` gives
`1/e = sin(θ/2) = cos(π/2 − θ/2)`, so `φ∞ = π/2 − θ/2`. The derivative of `cot(θ/2)` is
`−1/(2 sin²(θ/2))`; with `sin θ = 2 sin(θ/2) cos(θ/2)` the product
`(k/2E)(cos/sin) / (2 sin cos) · (k/4E)/sin²` is `(k/4E)²/sin⁴(θ/2)`.

Catalogue id: CM-12.
-/

namespace Coelestis.ClassicalMechanics

open Real Filter Topology

/-- Eccentricity `e = √(1 + 2EL²/(mk²))` of a Kepler/Coulomb orbit of a particle of mass `m`, energy `E`
and angular momentum `L` in the potential `k/r` (CM-01.10). -/
noncomputable def coulombEccentricity (m k E L : ℝ) : ℝ := √(1 + 2 * E * L ^ 2 / (m * k ^ 2))

/-- Polar equation `r(φ) = p / (e cos φ − 1)` of the repulsive Coulomb orbit (`p = L²/(mk)`, `e > 1`),
with the force centre at the origin and `φ` measured from the periapsis direction. -/
noncomputable def repulsiveOrbitRadius (p e φ : ℝ) : ℝ := p / (e * cos φ - 1)

/-- Polar angle `φ∞ = arccos(1/e)` of the asymptotes of the hyperbola of eccentricity `e`. -/
noncomputable def asymptoteAngle (e : ℝ) : ℝ := arccos (1 / e)

/-- Scattering (deflection) angle `θ = π − 2φ∞` between the incoming and outgoing asymptotes. -/
noncomputable def deflectionAngle (e : ℝ) : ℝ := π - 2 * asymptoteAngle e

/-- Rutherford impact parameter `b(θ) = (k/2E) cot(θ/2)` as a function of the scattering angle. -/
noncomputable def impactParameter (k E θ : ℝ) : ℝ := k / (2 * E) * cot (θ / 2)

/-- Classical differential cross section `dσ/dΩ = (b(θ)/sin θ) |db/dθ|` of an impact-parameter
function `b`. -/
noncomputable def differentialCrossSection (b : ℝ → ℝ) (θ : ℝ) : ℝ := b θ / sin θ * |deriv b θ|

/-- **CM-12.1.** With `E = mv²/2` and `L = mvb`, the orbit eccentricity is `√(1 + (2Eb/k)²)`. -/
theorem coulombEccentricity_of_impactParameter (m k v b : ℝ) (hm : 0 < m) (hk : k ≠ 0) :
    coulombEccentricity m k (m * v ^ 2 / 2) (m * v * b) = √(1 + (2 * (m * v ^ 2 / 2) * b / k) ^ 2) := by
  unfold coulombEccentricity
  congr 2
  field_simp

/-- **CM-12.2.** The repulsive Coulomb orbit `r = p/(e cos φ − 1)` (`p > 0`, `e > 1`) is positive for
`|φ| < φ∞` and runs off to infinity as `φ → φ∞` from below. -/
theorem repulsiveOrbit_asymptote (p e : ℝ) (hp : 0 < p) (he : 1 < e) :
    (∀ φ, |φ| < asymptoteAngle e → 0 < repulsiveOrbitRadius p e φ) ∧
      Tendsto (repulsiveOrbitRadius p e) (𝓝[<] asymptoteAngle e) atTop := by
  have he0 : 0 < e := by linarith
  have hinv0 : 0 < 1 / e := by positivity
  have hinv1 : 1 / e < 1 := by rw [div_lt_one he0]; exact he
  have hcosα : cos (asymptoteAngle e) = 1 / e := cos_arccos (by linarith) hinv1.le
  have hαle : asymptoteAngle e ≤ π := arccos_le_pi _
  have hα0 : 0 < asymptoteAngle e := arccos_pos.2 hinv1
  have key : ∀ φ, |φ| < asymptoteAngle e → 0 < e * cos φ - 1 := by
    intro φ hφ
    have hc : cos (asymptoteAngle e) < cos |φ| :=
      cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg φ) hαle hφ
    rw [cos_abs, hcosα] at hc
    have := mul_lt_mul_of_pos_left hc he0
    rw [mul_one_div_cancel he0.ne'] at this
    linarith
  refine ⟨fun φ hφ => div_pos hp (key φ hφ), ?_⟩
  have hcont : Tendsto (fun φ => e * cos φ - 1) (𝓝[<] asymptoteAngle e) (𝓝 0) := by
    have : Tendsto (fun φ => e * cos φ - 1) (𝓝 (asymptoteAngle e)) (𝓝 (e * cos (asymptoteAngle e) - 1)) :=
      ((continuous_const.mul continuous_cos).sub continuous_const).tendsto _
    rw [hcosα, mul_one_div_cancel he0.ne', sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ φ in 𝓝[<] asymptoteAngle e, (e * cos φ - 1) ∈ Set.Ioi (0 : ℝ) := by
    have : Set.Ioo 0 (asymptoteAngle e) ∈ 𝓝[<] asymptoteAngle e := Ioo_mem_nhdsLT hα0
    filter_upwards [this] with φ hφ
    exact key φ (by rw [abs_of_pos hφ.1]; exact hφ.2)
  have h2 : Tendsto (fun φ => e * cos φ - 1) (𝓝[<] asymptoteAngle e) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hcont, hpos⟩
  have h3 := (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hp
  refine h3.congr' (Eventually.of_forall fun φ => ?_)
  simp [repulsiveOrbitRadius, div_eq_mul_inv]

/-- **CM-12.3. Rutherford deflection formula.** For `k, E, b > 0` the deflection angle of the orbit of
eccentricity `√(1 + (2Eb/k)²)` lies in `(0, π)` and `tan(θ/2) = k/(2Eb)`. -/
theorem tan_half_deflectionAngle (k E b : ℝ) (hk : 0 < k) (hE : 0 < E) (hb : 0 < b) :
    0 < deflectionAngle (√(1 + (2 * E * b / k) ^ 2)) ∧
      deflectionAngle (√(1 + (2 * E * b / k) ^ 2)) < π ∧
      tan (deflectionAngle (√(1 + (2 * E * b / k) ^ 2)) / 2) = k / (2 * E * b) := by
  set θ := deflectionAngle (√(1 + (2 * E * b / k) ^ 2)) with hθdef
  set x := 2 * E * b / k with hx
  have hx0 : 0 < x := by positivity
  set e := √(1 + x ^ 2) with he
  have he0 : 0 < e := Real.sqrt_pos.2 (by positivity)
  have hesq : e ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have he1 : 1 < e := by nlinarith
  have hinv0 : 0 < 1 / e := by positivity
  have hinv1 : 1 / e < 1 := by rw [div_lt_one he0]; exact he1
  have hα0 : 0 < asymptoteAngle e := arccos_pos.2 hinv1
  have hα1 : asymptoteAngle e < π / 2 := arccos_lt_pi_div_two.2 hinv0
  have hcos : cos (asymptoteAngle e) = 1 / e := cos_arccos (by linarith) hinv1.le
  have hsin : sin (asymptoteAngle e) = x / e := by
    unfold asymptoteAngle
    rw [sin_arccos]
    rw [show 1 - (1 / e) ^ 2 = (x / e) ^ 2 by field_simp; linarith]
    exact Real.sqrt_sq (by positivity)
  have hθ2 : θ / 2 = π / 2 - asymptoteAngle e := by
    simp only [hθdef, deflectionAngle]; ring
  refine ⟨by simp only [hθdef, deflectionAngle]; linarith, by simp only [hθdef, deflectionAngle]; linarith, ?_⟩
  rw [hθ2, tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub, hcos, hsin, hx]
  field_simp

/-- **CM-12.4.** The impact parameter is recovered from the deflection angle: `b = (k/2E) cot(θ/2)`. -/
theorem impactParameter_deflectionAngle (k E b : ℝ) (hk : 0 < k) (hE : 0 < E) (hb : 0 < b) :
    impactParameter k E (deflectionAngle (√(1 + (2 * E * b / k) ^ 2))) = b := by
  obtain ⟨h0, hπ, htan⟩ := tan_half_deflectionAngle k E b hk hE hb
  set θ := deflectionAngle (√(1 + (2 * E * b / k) ^ 2))
  have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [tan_eq_sin_div_cos] at htan
  unfold impactParameter
  rw [cot_eq_cos_div_sin]
  have : cos (θ / 2) / sin (θ / 2) = 2 * E * b / k := by
    rw [← inv_div, htan, inv_div]
  rw [this]
  field_simp

/-- **CM-12.5.** Every `θ ∈ (0, π)` is the deflection angle of the impact parameter `(k/2E) cot(θ/2)`. -/
theorem deflectionAngle_impactParameter (k E θ : ℝ) (hk : 0 < k) (hE : 0 < E)
    (hθ0 : 0 < θ) (hθπ : θ < π) :
    deflectionAngle (√(1 + (2 * E * impactParameter k E θ / k) ^ 2)) = θ := by
  have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hx : 2 * E * impactParameter k E θ / k = cos (θ / 2) / sin (θ / 2) := by
    unfold impactParameter; rw [cot_eq_cos_div_sin]; field_simp
  have he : √(1 + (cos (θ / 2) / sin (θ / 2)) ^ 2) = 1 / sin (θ / 2) := by
    rw [show 1 + (cos (θ / 2) / sin (θ / 2)) ^ 2 = (1 / sin (θ / 2)) ^ 2 by
      have h1 := sin_sq_add_cos_sq (θ / 2)
      field_simp
      linear_combination h1]
    exact Real.sqrt_sq (by positivity)
  rw [hx, he, deflectionAngle, asymptoteAngle, one_div_one_div, ← cos_pi_div_two_sub,
    arccos_cos (by linarith) (by linarith)]
  ring

/-- **CM-12.6.** On `(0, π)`, `db/dθ = −(k/(4E)) / sin²(θ/2)`. -/
theorem hasDerivAt_impactParameter (k E θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < π) :
    HasDerivAt (impactParameter k E) (-(k / (4 * E)) / sin (θ / 2) ^ 2) θ := by
  have hs : sin (θ / 2) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hh : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id' θ).div_const 2
  have hc : HasDerivAt (fun t : ℝ => cos (t / 2)) (-sin (θ / 2) * (1 / 2)) θ :=
    hh.cos
  have hsn : HasDerivAt (fun t : ℝ => sin (t / 2)) (cos (θ / 2) * (1 / 2)) θ :=
    hh.sin
  have hq : HasDerivAt (fun t : ℝ => k / (2 * E) * (cos (t / 2) / sin (t / 2)))
      (k / (2 * E) * ((-sin (θ / 2) * (1 / 2) * sin (θ / 2) - cos (θ / 2) * (cos (θ / 2) * (1 / 2)))
        / sin (θ / 2) ^ 2)) θ :=
    (hc.div hsn hs).const_mul (k / (2 * E))
  have hval : k / (2 * E) * ((-sin (θ / 2) * (1 / 2) * sin (θ / 2) - cos (θ / 2) * (cos (θ / 2) * (1 / 2)))
        / sin (θ / 2) ^ 2) = -(k / (4 * E)) / sin (θ / 2) ^ 2 := by
    have h1 := sin_sq_add_cos_sq (θ / 2)
    rw [mul_div_assoc', div_left_inj₀ (pow_ne_zero 2 hs)]
    rw [show -sin (θ / 2) * (1 / 2) * sin (θ / 2) - cos (θ / 2) * (cos (θ / 2) * (1 / 2))
      = -(1 / 2) * (sin (θ / 2) ^ 2 + cos (θ / 2) ^ 2) by ring, h1]
    ring
  rw [hval] at hq
  refine hq.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [impactParameter, cot_eq_cos_div_sin]

/-- **CM-12.7. Rutherford cross section.** For `k, E > 0` and `0 < θ < π`,
`dσ/dΩ = (k/(4E))² / sin⁴(θ/2)`. -/
theorem rutherford_crossSection (k E θ : ℝ) (hk : 0 < k) (hE : 0 < E) (hθ0 : 0 < θ) (hθπ : θ < π) :
    differentialCrossSection (impactParameter k E) θ = (k / (4 * E)) ^ 2 / sin (θ / 2) ^ 4 := by
  have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  unfold differentialCrossSection
  rw [(hasDerivAt_impactParameter k E θ hθ0 hθπ).deriv]
  rw [abs_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity))]
  have h2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; ring_nf
  rw [h2, impactParameter, cot_eq_cos_div_sin]
  field_simp
  ring

end Coelestis.ClassicalMechanics

/-!
## Step 7 · the repulsive orbit from Newton's equation

Reuses the Kepler problem of CM-01 with force constant `k = −κ` (`m v̇ = κ r/|r|³`).
Written by Claude Opus 5.5 medium (built and verified as
`ClassicalMechanics.CM12RepulsiveCoulombOrbit`, merged into this module on 2026-12-25).
-/

namespace Coelestis.ClassicalMechanics

open Matrix

/-- **Repulsive eccentricity from the state.** For `m, κ > 0` and `r ≠ 0`, the reduced length
`|A|/(m κ)` of the Laplace–Runge–Lenz vector for the repulsive force constant `−κ` is
`√(1 + 2 E L²/(m κ²))`. -/
theorem repulsive_eccentricity_of_state {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (x w : Fin 3 → ℝ) (hx : x ≠ 0) :
    keplerNorm (laplaceRungeLenz m (-κ) x w) / (m * κ) =
      coulombEccentricity m κ (keplerEnergy m (-κ) x w)
        (keplerNorm (keplerAngularMomentum m x w)) := by
  have hmk : 0 < m * κ := mul_pos hm hκ
  have hNorm := laplaceRungeLenz_normSq m (-κ) hm.ne' x w hx
  have hA : 0 ≤ keplerNorm (laplaceRungeLenz m (-κ) x w) := Real.sqrt_nonneg _
  have hRadicand : 1 + 2 * keplerEnergy m (-κ) x w *
      keplerNorm (keplerAngularMomentum m x w) ^ 2 / (m * κ ^ 2) =
      (keplerNorm (laplaceRungeLenz m (-κ) x w) / (m * κ)) ^ 2 := by
    have hm0 : m ≠ 0 := hm.ne'
    have hκ0 : κ ≠ 0 := hκ.ne'
    rw [div_pow, hNorm]
    first | (field_simp; ring) | field_simp
  unfold coulombEccentricity
  rw [hRadicand]
  exact (Real.sqrt_sq (div_nonneg hA hmk.le)).symm

/-- **Repulsive conic from the state.** For a state with nonzero angular momentum and `φ` the
angle between `x` and `A`, `e cos φ − 1 > 0` and `|x| = p/(e cos φ − 1)`. -/
theorem repulsive_orbit_of_state {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (x w : Fin 3 → ℝ) (hx : x ≠ 0) (hL : keplerAngularMomentum m x w ≠ 0) (φ : ℝ)
    (hφ : x ⬝ᵥ laplaceRungeLenz m (-κ) x w =
      keplerNorm x * keplerNorm (laplaceRungeLenz m (-κ) x w) * Real.cos φ) :
    0 < keplerNorm (laplaceRungeLenz m (-κ) x w) / (m * κ) * Real.cos φ - 1 ∧
      keplerNorm x = repulsiveOrbitRadius
        (keplerNorm (keplerAngularMomentum m x w) ^ 2 / (m * κ))
        (keplerNorm (laplaceRungeLenz m (-κ) x w) / (m * κ)) φ := by
  have hmk : 0 < m * κ := mul_pos hm hκ
  have hNormPos : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < keplerNorm y := fun y hy => by
    have hne : y ⬝ᵥ y ≠ 0 := fun h' => hy (dotProduct_self_eq_zero.mp h')
    exact Real.sqrt_pos.2
      (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)) (Ne.symm hne))
  have hs := hNormPos x hx
  have hLpos : 0 < keplerNorm (keplerAngularMomentum m x w) ^ 2 :=
    pow_pos (hNormPos _ hL) 2
  have hConic := position_dot_laplaceRungeLenz m (-κ) x w
  rw [hφ] at hConic
  set a := keplerNorm (laplaceRungeLenz m (-κ) x w) * Real.cos φ with ha
  set s := keplerNorm x with hsDef
  set L2 := keplerNorm (keplerAngularMomentum m x w) ^ 2 with hL2
  have hProduct : s * (a - m * κ) = L2 := by
    rw [ha]
    linear_combination hConic
  have hDen : 0 < a - m * κ := by
    by_contra hNeg
    have hLe : a - m * κ ≤ 0 := not_lt.mp hNeg
    nlinarith
  have hRatio : keplerNorm (laplaceRungeLenz m (-κ) x w) / (m * κ) * Real.cos φ =
      a / (m * κ) := by
    rw [ha]
    ring
  rw [hRatio]
  have hDen' : 0 < a / (m * κ) - 1 := by
    rw [div_sub_one hmk.ne']
    exact div_pos hDen hmk
  refine ⟨hDen', ?_⟩
  unfold repulsiveOrbitRadius
  rw [hRatio, div_sub_one hmk.ne', div_div_div_cancel_right₀ hmk.ne', eq_div_iff hDen.ne']
  exact hProduct

/-- **Repulsive conic along Newton's equation.** Along a solution of `m v̇ = κ r/|r|³` with
nonzero angular momentum, at every time `|r| = p/(e cos φ − 1)` with `e cos φ > 1`, where `φ`
is the angle from the conserved Laplace–Runge–Lenz vector, `p = |L|²/(m κ)` and
`e = |A|/(m κ) = √(1 + 2 E L²/(m κ²))`. -/
theorem repulsive_orbit_of_motion {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) (t φ : ℝ)
    (hφ : r t ⬝ᵥ laplaceRungeLenz m (-κ) (r 0) (v 0) =
      keplerNorm (r t) * keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)) * Real.cos φ) :
    0 < keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)) / (m * κ) * Real.cos φ - 1 ∧
      keplerNorm (r t) = repulsiveOrbitRadius
        (keplerNorm (keplerAngularMomentum m (r 0) (v 0)) ^ 2 / (m * κ))
        (keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)) / (m * κ)) φ ∧
      keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)) / (m * κ) =
        coulombEccentricity m κ (keplerEnergy m (-κ) (r 0) (v 0))
          (keplerNorm (keplerAngularMomentum m (r 0) (v 0))) := by
  have hA := kepler_laplaceRungeLenz_const hm hK t
  have hLt := kepler_angularMomentum_const hK t
  have hLt0 : keplerAngularMomentum m (r t) (v t) ≠ 0 := by
    rw [hLt]
    exact hL
  rw [← hA] at hφ
  have hOrbit := repulsive_orbit_of_state hm hκ (r t) (v t) (hK.ne_zero t) hLt0 φ hφ
  rw [hA, hLt] at hOrbit
  exact ⟨hOrbit.1, hOrbit.2,
    repulsive_eccentricity_of_state hm hκ (r 0) (v 0) (hK.ne_zero 0)⟩

end Coelestis.ClassicalMechanics

/-!
## CM-12 · Escape and asymptotic directions of the repulsive Coulomb trajectory (CM-12.9)

**What changes against CM-12.8.** CM-12.8 shows that at every time the position lies on the
hyperbola `|r| = p/(e cos φ − 1)`. That the in- and outgoing directions are its asymptotes was
taken, not derived. Here, along Newton's equation with the repulsive force `κ r/|r|³` and
energy `E > 0`, the distance tends to infinity as `t → ±∞` and the cosine of the angle between
`r(t)` and the Laplace–Runge–Lenz vector `A` tends to `m κ/|A| = 1/e` in both limits.

**Proof sketch.** With `g = r · v`, Newton's equation and energy conservation give
`g' = |v|² + κ/(m|r|) = |v|²/2 + E/m ≥ E/m`. Two monotonicity arguments then give
`|r(t)|² ≥ |r(0)|² + 2 g(0) t + (E/m) t²`, which tends to infinity in both directions. The orbit
identity `r · A = |L|² + m κ |r|` gives `cos φ = (|L|²/|r| + m κ)/|A| → m κ/|A|`.

Not covered: which of the two asymptotes is the incoming one (the sign of `sin φ` at `±∞`,
from the monotone polar angle), hence the deflection angle as the angle between the limiting
velocities, and existence of trajectories.

Catalogue id: CM-12. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix Filter Topology Set

/-- Derivative of a dot product of two curves in `ℝ³`. -/
theorem rutherford_hasDerivAt_dot {a b : ℝ → Fin 3 → ℝ} {a' b' : Fin 3 → ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => a s ⬝ᵥ b s) (a' ⬝ᵥ b t + a t ⬝ᵥ b') t := by
  rw [hasDerivAt_pi] at ha hb
  refine ((((ha 0).mul (hb 0)).add ((ha 1).mul (hb 1))).add ((ha 2).mul (hb 2))).congr_deriv ?_
    |>.congr_of_eventuallyEq ?_
  · simp [dotProduct, Fin.sum_univ_three]; ring
  · exact Filter.Eventually.of_forall fun s => by simp [dotProduct, Fin.sum_univ_three]

theorem rutherford_dot_self_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem rutherford_keplerNorm_sq (x : Fin 3 → ℝ) : keplerNorm x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (rutherford_dot_self_nonneg x)

/-- **Escape of repulsive Coulomb motion.** Along Newton's equation with the repulsive force
`κ r/|r|³` and positive energy, `|r|² ≥ |r(0)|² + 2 (r(0)·v(0)) t + (E/m) t²` at every time. -/
theorem repulsive_normSq_lower_bound {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v) (t : ℝ) :
    r 0 ⬝ᵥ r 0 + 2 * (r 0 ⬝ᵥ v 0) * t + keplerEnergy m (-κ) (r 0) (v 0) / m * t ^ 2 ≤
      r t ⬝ᵥ r t := by
  set E := keplerEnergy m (-κ) (r 0) (v 0)
  set c := E / m
  have hf (s : ℝ) : HasDerivAt (fun u => r u ⬝ᵥ r u) (2 * (r s ⬝ᵥ v s)) s := by
    have h := rutherford_hasDerivAt_dot (hK.hasDerivAt_pos s) (hK.hasDerivAt_pos s)
    convert h using 1
    rw [dotProduct_comm (v s) (r s)]; ring
  have hg (s : ℝ) : HasDerivAt (fun u => r u ⬝ᵥ v u)
      (v s ⬝ᵥ v s + r s ⬝ᵥ (-(-κ / (m * keplerNorm (r s) ^ 3)) • r s)) s :=
    rutherford_hasDerivAt_dot (hK.hasDerivAt_pos s) (hK.hasDerivAt_vel s)
  have hg' (s : ℝ) : c ≤ v s ⬝ᵥ v s + r s ⬝ᵥ (-(-κ / (m * keplerNorm (r s) ^ 3)) • r s) := by
    have hE := kepler_energy_const hm hK s
    have hn : 0 < keplerNorm (r s) := by
      have h0 := hK.ne_zero s
      unfold keplerNorm
      apply Real.sqrt_pos.2
      rcases lt_or_eq_of_le (rutherford_dot_self_nonneg (r s)) with h | h
      · exact h
      · exact absurd (dotProduct_self_eq_zero.mp h.symm) h0
    have hsq := rutherford_keplerNorm_sq (r s)
    rw [dotProduct_smul, smul_eq_mul, ← hsq]
    simp only [keplerEnergy, neg_div, sub_neg_eq_add] at hE
    have hvv := rutherford_dot_self_nonneg (v s)
    have key : v s ⬝ᵥ v s + -(-κ / (m * keplerNorm (r s) ^ 3)) * keplerNorm (r s) ^ 2 =
        v s ⬝ᵥ v s + κ / (m * keplerNorm (r s)) := by
      field_simp
    rw [key]
    have hEq : κ / keplerNorm (r s) = E - m * (v s ⬝ᵥ v s) / 2 := by
      simp only [E, keplerEnergy, neg_div, sub_neg_eq_add]; linarith
    have : κ / (m * keplerNorm (r s)) = (κ / keplerNorm (r s)) / m := by
      field_simp
    rw [this, hEq]
    simp only [c]
    have : (E - m * (v s ⬝ᵥ v s) / 2) / m = E / m - (v s ⬝ᵥ v s) / 2 := by
      field_simp
    rw [this]
    linarith
  -- k(s) = g(s) - g(0) - c s is monotone with k 0 = 0
  set k : ℝ → ℝ := fun s => r s ⬝ᵥ v s - r 0 ⬝ᵥ v 0 - c * s
  have hk (s : ℝ) : HasDerivAt k
      (v s ⬝ᵥ v s + r s ⬝ᵥ (-(-κ / (m * keplerNorm (r s) ^ 3)) • r s) - c) s := by
    have := ((hg s).sub_const (r 0 ⬝ᵥ v 0)).sub ((hasDerivAt_id s).const_mul c)
    convert this using 1
    · funext u
      simp [k]
    · ring
  have hkMono : Monotone k := monotone_of_hasDerivAt_nonneg hk fun s => by
    simpa using sub_nonneg.mpr (hg' s)
  have hk0 : k 0 = 0 := by simp [k]
  set h : ℝ → ℝ := fun s => r s ⬝ᵥ r s - r 0 ⬝ᵥ r 0 - 2 * (r 0 ⬝ᵥ v 0) * s - c * s ^ 2
  have hh (s : ℝ) : HasDerivAt h (2 * k s) s := by
    have h1 := (((hf s).sub_const (r 0 ⬝ᵥ r 0)).sub
      ((hasDerivAt_id s).const_mul (2 * (r 0 ⬝ᵥ v 0)))).sub
      ((hasDerivAt_pow 2 s).const_mul c)
    convert h1 using 1
    · funext u; simp [h]
    · simp [k]; ring
  have hhCont : Continuous h := continuous_iff_continuousAt.2 fun s => (hh s).continuousAt
  have hh0 : h 0 = 0 := by simp [h]
  have hNonneg : 0 ≤ h t := by
    rcases le_total 0 t with ht | ht
    · have hMono : MonotoneOn h (Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hhCont.continuousOn
          (fun x _ => (hh x).hasDerivWithinAt) (fun x hx => by
            rw [interior_Ici] at hx
            have := hkMono (le_of_lt (mem_Ioi.mp hx)); rw [hk0] at this; linarith)
      have := hMono (mem_Ici.mpr le_rfl) ht ht
      rwa [hh0] at this
    · have hAnti : AntitoneOn h (Iic 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0) hhCont.continuousOn
          (fun x _ => (hh x).hasDerivWithinAt) (fun x hx => by
            rw [interior_Iic] at hx
            have := hkMono (le_of_lt (mem_Iio.mp hx)); rw [hk0] at this; linarith)
      have := hAnti ht (mem_Iic.mpr le_rfl) ht
      rwa [hh0] at this
  simp only [h] at hNonneg
  linarith

/-- **The repulsive trajectory escapes and approaches the asymptote cone (CM-12.9).** Along
Newton's equation with the repulsive Coulomb force `κ r/|r|³` and positive energy `E`, the
distance tends to infinity as `t → +∞` and as `t → −∞`, and the cosine of the angle between `r(t)`
and the conserved Laplace–Runge–Lenz vector `A` tends to `m κ/|A| = 1/e` in both limits. So the
incoming and outgoing directions lie on the asymptotes `cos φ = 1/e` of the hyperbola. -/
theorem repulsive_escape_asymptote {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hE : 0 < keplerEnergy m (-κ) (r 0) (v 0)) :
    Tendsto (fun t => keplerNorm (r t)) atTop atTop ∧
      Tendsto (fun t => keplerNorm (r t)) atBot atTop ∧
      Tendsto (fun t => r t ⬝ᵥ laplaceRungeLenz m (-κ) (r 0) (v 0) /
          (keplerNorm (r t) * keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)))) atTop
        (𝓝 (m * κ / keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)))) ∧
      Tendsto (fun t => r t ⬝ᵥ laplaceRungeLenz m (-κ) (r 0) (v 0) /
          (keplerNorm (r t) * keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)))) atBot
        (𝓝 (m * κ / keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)))) := by
  set E := keplerEnergy m (-κ) (r 0) (v 0)
  set A := laplaceRungeLenz m (-κ) (r 0) (v 0)
  set L := keplerAngularMomentum m (r 0) (v 0)
  set c := E / m with hc
  have hcpos : 0 < c := div_pos hE hm
  set a := r 0 ⬝ᵥ r 0
  set b := 2 * (r 0 ⬝ᵥ v 0)
  -- quadratic lower bound with completed square
  have hLower (t : ℝ) : c / 2 * t ^ 2 + (a - b ^ 2 / (2 * c)) ≤ r t ⬝ᵥ r t := by
    have h := repulsive_normSq_lower_bound hm hκ hK t
    have hsq : 0 ≤ c / 2 * (t + b / c) ^ 2 := by positivity
    have : c / 2 * (t + b / c) ^ 2 = c / 2 * t ^ 2 + b * t + b ^ 2 / (2 * c) := by
      field_simp; ring
    nlinarith [this]
  have hQuadTop : Tendsto (fun t : ℝ => c / 2 * t ^ 2 + (a - b ^ 2 / (2 * c))) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_pow_atTop (two_ne_zero)).const_mul_atTop (by positivity))
  have hQuadBot : Tendsto (fun t : ℝ => c / 2 * t ^ 2 + (a - b ^ 2 / (2 * c))) atBot atTop := by
    have hsq : Tendsto (fun t : ℝ => t ^ 2) atBot atTop := by
      have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop
      simpa [Function.comp_def, neg_sq] using this
    exact tendsto_atTop_add_const_right _ _ (hsq.const_mul_atTop (by positivity))
  have hNorm {l : Filter ℝ} (hq : Tendsto (fun t : ℝ => c / 2 * t ^ 2 + (a - b ^ 2 / (2 * c))) l atTop) :
      Tendsto (fun t => keplerNorm (r t)) l atTop := by
    have hdot : Tendsto (fun t => r t ⬝ᵥ r t) l atTop :=
      tendsto_atTop_mono hLower hq
    exact Real.tendsto_sqrt_atTop.comp hdot
  have hTop := hNorm hQuadTop
  have hBot := hNorm hQuadBot
  -- |A| > 0
  have hA0 : 0 < keplerNorm A := by
    have hAsq := laplaceRungeLenz_normSq m (-κ) hm.ne' (r 0) (v 0) (hK.ne_zero 0)
    have hpos : 0 < keplerNorm A ^ 2 := by
      rw [hAsq]
      have : 0 ≤ 2 * m * E * keplerNorm L ^ 2 := by positivity
      nlinarith [mul_pos hm hκ]
    rcases (Real.sqrt_nonneg (A ⬝ᵥ A)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h' : keplerNorm A = 0 := h.symm
      rw [h'] at hpos
      norm_num at hpos
  -- the cosine identity
  have hCos (t : ℝ) (ht : keplerNorm (r t) ≠ 0) :
      r t ⬝ᵥ A / (keplerNorm (r t) * keplerNorm A) =
        (keplerNorm L ^ 2 / keplerNorm (r t) + m * κ) / keplerNorm A := by
    have h := position_dot_laplaceRungeLenz m (-κ) (r t) (v t)
    rw [kepler_laplaceRungeLenz_const hm hK t, kepler_angularMomentum_const hK t] at h
    rw [h]
    field_simp
    ring
  have hLim {l : Filter ℝ} (hl : Tendsto (fun t => keplerNorm (r t)) l atTop) :
      Tendsto (fun t => r t ⬝ᵥ A / (keplerNorm (r t) * keplerNorm A)) l
        (𝓝 (m * κ / keplerNorm A)) := by
    have h1 : Tendsto (fun t => (keplerNorm L ^ 2 / keplerNorm (r t) + m * κ) / keplerNorm A) l
        (𝓝 ((0 + m * κ) / keplerNorm A)) :=
      (((tendsto_const_nhds (x := keplerNorm L ^ 2)).div_atTop hl).add tendsto_const_nhds).div_const _
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with t ht
    exact (hCos t ht.ne').symm
  exact ⟨hTop, hBot, hLim hTop, hLim hBot⟩

end Coelestis.ClassicalMechanics
