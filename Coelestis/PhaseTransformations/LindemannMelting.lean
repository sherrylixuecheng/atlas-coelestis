import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Coelestis.Nonequilibrium.OrnsteinUhlenbeck

/-!
# PT-15 · Lindemann melting criterion, Einstein-oscillator version (proof)

Proofs of the statements in `CoelestisStatements/PhaseTransformations/LindemannMelting.lean`,
under the same names. Catalogue id PT-15.

**Proof sketch.** The one-dimensional moment `∫ x² e^{−b x²} = √(π/b)/(2b)` is read off NE-07's
`ouStationaryDensity_variance` (Mathlib's `gaussianReal` variance) with `γ = 2b`, `D = 1`; with
Mathlib's `integral_gaussian` it gives the ratio `1/(2b)`, and `b = M ω² / (2 k T)` gives
`k T / (M ω²)`. On `ℝ × ℝ × ℝ` with the product Lebesgue measure the Boltzmann weight factorizes
as `g(x) g(y) g(z)` with `g = e^{−b x²}`; `integral_prod_mul` (Fubini for products) splits each
of the three terms of `(x² + y² + z²) g g g` into products of one-dimensional integrals, so the
numerator is `3 · √(π/b)³ / (2b)` and the denominator `√(π/b)³`. The rms displacement and the
Lindemann temperature are then algebra with `Real.sqrt`: `√` is strictly monotone on `[0, ∞)`,
and `√(3 k T_m / (M ω²)) = √((c a)²) = c a`.
-/

namespace Coelestis.PhaseTransformations

open Real MeasureTheory Filter Topology Set

/-! ### Equipartition from the Boltzmann distribution -/

/-- One-dimensional Boltzmann weight `exp(−V(x)/(k T))` of a classical harmonic oscillator with
potential `V(x) = M ω² x² / 2`. -/
noncomputable def oscWeight (M ω k T x : ℝ) : ℝ := exp (-(M * ω ^ 2 * x ^ 2 / 2) / (k * T))

/-- Thermal mean of `x²` in the Boltzmann (Gaussian) distribution of one Cartesian direction:
`∫ x² e^{−V/kT} dx / ∫ e^{−V/kT} dx`. -/
noncomputable def meanSquare1D (M ω k T : ℝ) : ℝ :=
  (∫ x, x ^ 2 * oscWeight M ω k T x) / ∫ x, oscWeight M ω k T x

/-- Boltzmann weight `exp(−V(r)/(k T))` of a classical isotropic three-dimensional harmonic
oscillator, `V(r) = M ω² |r|² / 2`, `r = (x, y, z) ∈ ℝ × ℝ × ℝ`. -/
noncomputable def oscWeight3 (M ω k T : ℝ) (r : ℝ × ℝ × ℝ) : ℝ :=
  exp (-(M * ω ^ 2 * (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2) / 2) / (k * T))

/-- Thermal mean square displacement `⟨|r|²⟩ = ∫ |r|² e^{−V/kT} d³r / ∫ e^{−V/kT} d³r` of the
isotropic three-dimensional oscillator (Lebesgue measure on `ℝ × ℝ × ℝ`). -/
noncomputable def meanSquare3D (M ω k T : ℝ) : ℝ :=
  (∫ r, (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2) * oscWeight3 M ω k T r) / ∫ r, oscWeight3 M ω k T r

private lemma integrable_sq_mul_exp {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 2 * exp (-b * x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]

private lemma integral_sq_mul_exp {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * exp (-b * x ^ 2) = √(π / b) / (2 * b) := by
  have hvar := Nonequilibrium.ouStationaryDensity_variance (γ := 2 * b) (D := 1) (by positivity)
    one_pos
  have hZ : 0 < √(2 * π * 1 / (2 * b)) := sqrt_pos.2 (by positivity)
  have hfun : (fun x : ℝ => x ^ 2 * Nonequilibrium.ouStationaryDensity (2 * b) 1 x) =
      fun x => (x ^ 2 * exp (-b * x ^ 2)) / √(2 * π * 1 / (2 * b)) := by
    funext x
    rw [Nonequilibrium.ouStationaryDensity, show -(2 * b) * x ^ 2 / (2 * 1) = -b * x ^ 2 by ring]
    ring
  rw [hfun, integral_div] at hvar
  have hπ : 2 * π * 1 / (2 * b) = π / b := by field_simp
  rw [hπ] at hvar hZ
  rw [div_eq_iff hZ.ne'] at hvar
  rw [hvar]
  field_simp

/-- **Gaussian second moment.** For `b > 0`, `∫ x² e^{−b x²} dx / ∫ e^{−b x²} dx = 1/(2b)`. -/
theorem gaussian_second_moment {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, x ^ 2 * exp (-b * x ^ 2)) / (∫ x : ℝ, exp (-b * x ^ 2)) = 1 / (2 * b) := by
  rw [integral_sq_mul_exp hb, integral_gaussian]
  have : 0 < √(π / b) := sqrt_pos.2 (by positivity)
  field_simp

private lemma oscWeight_eq {M ω k T : ℝ} (hk : 0 < k) (hT : 0 < T) (x : ℝ) :
    oscWeight M ω k T x = exp (-(M * ω ^ 2 / (2 * (k * T))) * x ^ 2) := by
  unfold oscWeight
  congr 1
  field_simp

/-- **Equipartition per Cartesian direction.** For `M, ω, k, T > 0` the Boltzmann distribution of
`V = M ω² x² / 2` has `⟨x²⟩ = k T / (M ω²)`, i.e. `⟨V⟩ = k T / 2`. -/
theorem meanSquare1D_eq {M ω k T : ℝ} (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) (hT : 0 < T) :
    meanSquare1D M ω k T = k * T / (M * ω ^ 2) := by
  have hb : 0 < M * ω ^ 2 / (2 * (k * T)) := by positivity
  unfold meanSquare1D
  simp_rw [oscWeight_eq hk hT]
  rw [gaussian_second_moment hb]
  field_simp

private lemma integral3 (f g h : ℝ → ℝ) :
    ∫ r : ℝ × ℝ × ℝ, f r.1 * (g r.2.1 * h r.2.2) = (∫ x, f x) * ((∫ y, g y) * ∫ z, h z) := by
  rw [Measure.volume_eq_prod, integral_prod_mul f (fun p : ℝ × ℝ => g p.1 * h p.2),
    Measure.volume_eq_prod, integral_prod_mul]

private lemma integrable3 {f g h : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) :
    Integrable (fun r : ℝ × ℝ × ℝ => f r.1 * (g r.2.1 * h r.2.2)) := by
  rw [Measure.volume_eq_prod]
  have : Integrable (fun p : ℝ × ℝ => g p.1 * h p.2) := by
    rw [Measure.volume_eq_prod]; exact hg.mul_prod hh
  exact hf.mul_prod this

/-- **Equipartition for the isotropic three-dimensional oscillator.** For `M, ω, k, T > 0` the
Boltzmann distribution `∝ exp(−M ω² |r|² / (2 k T))` on `ℝ³` has `⟨|r|²⟩ = 3 k T / (M ω²)`. -/
theorem meanSquare3D_eq {M ω k T : ℝ} (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) (hT : 0 < T) :
    meanSquare3D M ω k T = 3 * k * T / (M * ω ^ 2) := by
  set b := M * ω ^ 2 / (2 * (k * T)) with hbdef
  have hb : 0 < b := by positivity
  set g : ℝ → ℝ := fun x => exp (-b * x ^ 2) with hgdef
  set q : ℝ → ℝ := fun x => x ^ 2 * exp (-b * x ^ 2) with hqdef
  have hw : ∀ r : ℝ × ℝ × ℝ, oscWeight3 M ω k T r = g r.1 * (g r.2.1 * g r.2.2) := by
    intro r
    simp only [oscWeight3, hgdef, ← exp_add]
    congr 1
    rw [hbdef]
    field_simp
    ring
  have hnum : ∀ r : ℝ × ℝ × ℝ, (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2) * oscWeight3 M ω k T r =
      q r.1 * (g r.2.1 * g r.2.2) + g r.1 * (q r.2.1 * g r.2.2) + g r.1 * (g r.2.1 * q r.2.2) := by
    intro r
    rw [hw]
    simp only [hgdef, hqdef]
    ring
  have hgI : Integrable g := integrable_exp_neg_mul_sq hb
  have hqI : Integrable q := integrable_sq_mul_exp hb
  have hG : ∫ x, g x = √(π / b) := integral_gaussian b
  have hQ : ∫ x, q x = √(π / b) / (2 * b) := integral_sq_mul_exp hb
  unfold meanSquare3D
  simp_rw [hnum, hw]
  have h12 : Integrable (fun r : ℝ × ℝ × ℝ =>
      q r.1 * (g r.2.1 * g r.2.2) + g r.1 * (q r.2.1 * g r.2.2)) :=
    (integrable3 hqI hgI hgI).add (integrable3 hgI hqI hgI)
  rw [integral_add h12 (integrable3 hgI hgI hqI),
    integral_add (integrable3 hqI hgI hgI) (integrable3 hgI hqI hgI),
    integral3, integral3, integral3, integral3, hG, hQ]
  have hs : 0 < √(π / b) := sqrt_pos.2 (by positivity)
  rw [hbdef]
  field_simp
  ring

/-! ### Root-mean-square displacement -/

/-- Classical rms displacement `u(T) = √(3 k T / (M ω²))` of an Einstein oscillator. -/
noncomputable def rmsDisplacement (M ω k T : ℝ) : ℝ := √(3 * k * T / (M * ω ^ 2))

/-- For `T > 0` the rms displacement is the square root of the Boltzmann mean square
displacement `⟨|r|²⟩`. -/
theorem rmsDisplacement_eq_sqrt_meanSquare3D {M ω k T : ℝ} (hM : 0 < M) (hω : 0 < ω)
    (hk : 0 < k) (hT : 0 < T) :
    rmsDisplacement M ω k T = √(meanSquare3D M ω k T) := by
  rw [meanSquare3D_eq hM hω hk hT, rmsDisplacement]

/-- `u(0) = 0`. -/
theorem rmsDisplacement_zero (M ω k : ℝ) : rmsDisplacement M ω k 0 = 0 := by
  simp [rmsDisplacement]

/-- `u(T)` is strictly increasing in `T ≥ 0`. -/
theorem rmsDisplacement_strictMonoOn {M ω k : ℝ} (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) :
    StrictMonoOn (rmsDisplacement M ω k) (Ici 0) := by
  intro T₁ hT₁ T₂ _ hlt
  have hc : 0 < 3 * k / (M * ω ^ 2) := by positivity
  unfold rmsDisplacement
  have hT₁' : 0 ≤ T₁ := hT₁
  have e : ∀ T, 3 * k * T / (M * ω ^ 2) = 3 * k / (M * ω ^ 2) * T := fun T => by ring
  rw [e, e, sqrt_lt_sqrt_iff (by positivity)]
  exact mul_lt_mul_of_pos_left hlt hc

/-- `u(T) → ∞` as `T → ∞`. -/
theorem tendsto_rmsDisplacement_atTop {M ω k : ℝ} (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) :
    Tendsto (rmsDisplacement M ω k) atTop atTop := by
  have hc : 0 < 3 * k / (M * ω ^ 2) := by positivity
  have e : rmsDisplacement M ω k = fun T => √(3 * k / (M * ω ^ 2) * T) := by
    funext T; rw [rmsDisplacement]; congr 1; ring
  rw [e]
  exact tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hc)

/-! ### Lindemann criterion -/

/-- Lindemann melting temperature `T_m = c² M ω² a² / (3 k)`. -/
noncomputable def lindemannTemperature (c a M ω k : ℝ) : ℝ := c ^ 2 * M * ω ^ 2 * a ^ 2 / (3 * k)

/-- The Lindemann temperature is positive. -/
theorem lindemannTemperature_pos {c a M ω k : ℝ} (hc : 0 < c) (ha : 0 < a) (hM : 0 < M)
    (hω : 0 < ω) (hk : 0 < k) : 0 < lindemannTemperature c a M ω k := by
  unfold lindemannTemperature; positivity

/-- At `T_m` the rms displacement equals the fraction `c` of the spacing `a`. -/
theorem rmsDisplacement_lindemannTemperature {c a M ω k : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) :
    rmsDisplacement M ω k (lindemannTemperature c a M ω k) = c * a := by
  unfold rmsDisplacement lindemannTemperature
  have : 3 * k * (c ^ 2 * M * ω ^ 2 * a ^ 2 / (3 * k)) / (M * ω ^ 2) = (c * a) ^ 2 := by
    field_simp
  rw [this, sqrt_sq (by positivity)]

/-- Any temperature `T ≥ 0` at which the rms displacement reaches `c a` is
`T_m = c² M ω² a² / (3 k)`. -/
theorem eq_lindemannTemperature_of_rmsDisplacement_eq {c a M ω k T : ℝ} (hc : 0 < c)
    (ha : 0 < a) (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) (hT : 0 ≤ T)
    (hu : rmsDisplacement M ω k T = c * a) :
    T = lindemannTemperature c a M ω k := by
  have hTm := lindemannTemperature_pos hc ha hM hω hk
  exact (rmsDisplacement_strictMonoOn hM hω hk).injOn (mem_Ici.2 hT) (mem_Ici.2 hTm.le)
    (hu.trans (rmsDisplacement_lindemannTemperature hc ha hM hω hk).symm)

/-- **Lindemann criterion.** There is exactly one temperature `T > 0` at which the rms
displacement reaches `c a` (it is `T_m`, by `rmsDisplacement_lindemannTemperature`). -/
theorem existsUnique_lindemannTemperature {c a M ω k : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) :
    ∃! T : ℝ, 0 < T ∧ rmsDisplacement M ω k T = c * a := by
  refine ⟨lindemannTemperature c a M ω k,
    ⟨lindemannTemperature_pos hc ha hM hω hk, rmsDisplacement_lindemannTemperature hc ha hM hω hk⟩,
    fun T ⟨hT, hu⟩ => eq_lindemannTemperature_of_rmsDisplacement_eq hc ha hM hω hk hT.le hu⟩

/-- **Solid below, melted at and above `T_m`.** For `T ≥ 0`, `u(T) < c a ↔ T < T_m`. -/
theorem rmsDisplacement_lt_iff {c a M ω k T : ℝ} (hc : 0 < c) (ha : 0 < a) (hM : 0 < M)
    (hω : 0 < ω) (hk : 0 < k) (hT : 0 ≤ T) :
    rmsDisplacement M ω k T < c * a ↔ T < lindemannTemperature c a M ω k := by
  rw [← rmsDisplacement_lindemannTemperature hc ha hM hω hk]
  exact (rmsDisplacement_strictMonoOn hM hω hk).lt_iff_lt (mem_Ici.2 hT)
    (mem_Ici.2 (lindemannTemperature_pos hc ha hM hω hk).le)

/-! ### Einstein-temperature form -/

/-- Einstein temperature `Θ_E = ħ ω / k`. -/
noncomputable def einsteinTemperature (ħ ω k : ℝ) : ℝ := ħ * ω / k

/-- With `ω = k Θ_E / ħ`, `T_m = c² M k Θ_E² a² / (3 ħ²)`. -/
theorem lindemannTemperature_eq_einstein {c a M ω k ħ : ℝ} (hk : k ≠ 0) (hħ : ħ ≠ 0) :
    lindemannTemperature c a M ω k =
      c ^ 2 * M * k * einsteinTemperature ħ ω k ^ 2 * a ^ 2 / (3 * ħ ^ 2) := by
  unfold lindemannTemperature einsteinTemperature
  field_simp

end Coelestis.PhaseTransformations
