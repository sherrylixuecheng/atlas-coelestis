import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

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

**Assumptions** (explicit hypotheses): `k > 0` (repulsive), `E > 0` (unbound), `b > 0`, and
`0 < θ < π` where the cross section is evaluated.

**Not derived here, and not covered.** That the trajectory of Newton's equation `m r̈ = k r/|r|³`
*is* the hyperbola `r = p/(e cos φ − 1)` with `e` and `p` as above: steps 2–3 start from the polar
orbit equation and from the eccentricity–energy relation, which are the content of CM-01 (proved
there for the attractive case; the repulsive case is the same algebra with `k < 0`, not yet stated
in Lean). This file deliberately does not import CM-01. Also not covered: the attractive Coulomb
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

