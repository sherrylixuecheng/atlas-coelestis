import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# NP-05 · Yukawa potential from static exchange of a massive boson (proof)

**Theory.** A point source of strength `g` at the origin coupled to a scalar field of mass `m`
(in units `ħ = c = 1`, so `m` is an inverse length) produces the static field that solves the
static Klein–Gordon (screened Poisson) equation `(−∇² + m²) φ = g δ³(x)`. Away from the source
the solution is the Yukawa potential
`φ(r) = g e^{−m r} / (4π r)`.
Here we prove, for this explicit radial function:

1. **Field equation, radial form.** For `r > 0`, with the radial Laplacian of a function of `r`
   written as `(1/r) (r φ)''`, `−(1/r)(r φ)'' + m² φ = 0` (`yukawa_radial_kleinGordon`).
2. **Field equation in three dimensions.** For every `x ≠ 0` in `ℝ³` (Mathlib's
   `EuclideanSpace ℝ (Fin 3)`), the Laplacian `Δ` of Mathlib (trace of the second derivative)
   of `x ↦ φ(‖x‖)` satisfies `−Δφ + m² φ = 0` (`yukawa_laplacian_kleinGordon`). It rests on the
   general radial formula `Δ (F ∘ ‖·‖) = F'' + (n − 1) F'/r` on an `n`-dimensional real inner
   product space away from the origin (`laplacian_radial`).
3. **Source strength (flux condition).** `−4π r² φ'(r) → g` as `r → 0⁺`: the flux of `−∇φ`
   through a small sphere equals the source strength, which fixes the `1/(4π)` normalisation
   (`yukawa_flux_tendsto`).
4. **Coulomb limit.** At `m = 0`, `φ(r) = g / (4π r)` (`yukawa_zero_mass`).
5. **Range `1/m`.** `r φ(r) = (g/4π) e^{−m r}` exactly, so for `m > 0` increasing `r` by `1/m`
   lowers `r φ(r)` by the factor `e` (`yukawa_range`), and `r φ(r) → 0` and `φ(r) → 0` as
   `r → ∞` (`tendsto_mul_yukawa`, `tendsto_yukawa`).
6. **Uniqueness.** For `m > 0`, any `φ` on `r > 0` whose `u = r φ` satisfies `u'' = m² u`
   (written with an explicit first derivative `v = u'`) and with `φ(r) → 0` as `r → ∞` is a
   Yukawa potential `g e^{−m r}/(4π r)` for some strength `g` (`yukawa_unique`).

**Setting and assumptions.** Real `g` and `m`; `m > 0` where a finite range or decay is
claimed (hypothesis `hm`), any real `m` for the field equation and flux. Only `r > 0`
(resp. `x ≠ 0`) is considered: the delta-function source at the origin is represented solely
by the flux limit (3), not as a distribution. At `r = 0` the definition returns `0` (Lean's
`x / 0 = 0`); no statement uses that value. The field is static, scalar and classical.

**Not covered here.** The distributional identity `(−∇² + m²) φ = g δ³` on all of `ℝ³`; the
derivation of the static equation from a Lagrangian or from one-boson exchange between
nucleons (the Fourier transform `g²/(q² + m²)` of the propagator); spin, isospin and tensor
structure of one-pion exchange; uniqueness among non-radial solutions; the identification of
`m` with the pion mass and the numerical range `≈ 1.4 fm`.

Proofs of the statements in `CoelestisStatements/NuclearPhysics/Yukawa.lean`, under the same
names. Catalogue id NP-05.

**Proof sketch.** (1) For `r > 0`, `r φ(r) = (g/4π) e^{−m r}` near `r`, whose second derivative
is `m²` times itself. (2) Away from `0`, `∇(F ∘ ‖·‖)(y) = (F'(‖y‖)/‖y‖) y`; differentiating once
more and summing `⟨eᵢ, eᵢ⟩ = 1` and `Σ ⟨x, eᵢ⟩² = ‖x‖²` over an orthonormal basis gives
`F'' + (n − 1)F'/r`; with `φ' = −g e^{−mr}(1 + mr)/(4πr²)` and
`φ'' = g e^{−mr}(m²r² + 2mr + 2)/(4πr³)`, `φ'' + 2φ'/r = m² φ`. (3) `−4πr² φ' = g e^{−mr}(1 + mr)`
is continuous with value `g` at `0`. (6) `p = u' + m u` and `q = u' − m u` satisfy `p' = m p`,
`q' = −m q`, so `p e^{−mr}` and `q e^{mr}` are constant on `(0, ∞)`; `p = A e^{mr}`,
`q = B e^{−mr}`. Then `p/r = 2m φ + q/r → 0` while `|A| e^{mr}/r ≥ |A| m`, so `A = 0` and
`φ = −B e^{−mr}/(2m r)`.

The vendored `Stoodfast.Chemistry.Electrolyte.debye_exp_solves` (one-dimensional Debye
screening with the Debye length built from electrolyte constants) is the same exponential
calculus but is not reused: its length is fixed to the Debye expression, not a free `1/m`.
-/

namespace Coelestis.NuclearPhysics

open Real Filter Topology InnerProductSpace Laplacian

/-- The Yukawa potential `φ(r) = g e^{−m r} / (4π r)` of a point source of strength `g`
exchanging a boson of mass `m` (inverse range), as a function of the distance `r`. -/
noncomputable def yukawa (g m r : ℝ) : ℝ := g * Real.exp (-(m * r)) / (4 * π * r)

private theorem hasFDerivAt_norm_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) ((‖x‖)⁻¹ • innerSL ℝ x) x := by
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have h2 := h1.sqrt hpos.ne'
  have heq : (fun y : E => ‖y‖) = fun y => Real.sqrt (‖y‖ ^ 2) := by
    funext y; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [heq]
  convert h2 using 1
  rw [Real.sqrt_sq (norm_nonneg _)]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  ext v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp
  push_cast; ring

private theorem mul_yukawa (g m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r * yukawa g m r = g / (4 * π) * Real.exp (-(m * r)) := by
  unfold yukawa; field_simp

private theorem yukawa_hasDerivAt (g m : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (yukawa g m) (-(g * Real.exp (-(m * r)) * (1 + m * r)) / (4 * π * r ^ 2)) r := by
  have h1 : HasDerivAt (fun s => g * Real.exp (-(m * s))) (g * (Real.exp (-(m * r)) * -(m * 1))) r :=
    (((hasDerivAt_id r).const_mul m).neg.exp).const_mul g
  have h2 : HasDerivAt (fun s => 4 * π * s) (4 * π * 1) r := (hasDerivAt_id r).const_mul _
  exact (h1.div h2 (by positivity)).congr_deriv (by field_simp; ring)

private theorem yukawa_deriv_hasDerivAt (g m : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => -(g * Real.exp (-(m * s)) * (1 + m * s)) / (4 * π * s ^ 2))
      (g * Real.exp (-(m * r)) * (m ^ 2 * r ^ 2 + 2 * m * r + 2) / (4 * π * r ^ 3)) r := by
  have h1 := (((((hasDerivAt_id r).const_mul m).neg.exp).const_mul g).mul
      (((hasDerivAt_id r).const_mul m).const_add 1)).neg
  have h2 := ((hasDerivAt_id r).pow 2).const_mul (4 * π)
  exact (h1.div h2 (by simp; positivity)).congr_deriv (by simp; field_simp; ring)

/-- **Radial Laplacian.** On a finite-dimensional real inner product space of dimension `n`,
if `F` has first and second derivatives `F'`, `F''` at every `r > 0`, then away from the
origin `Δ (x ↦ F ‖x‖) = F''(r) + (n − 1) F'(r)/r` with `r = ‖x‖`. -/
theorem laplacian_radial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F F' F'' : ℝ → ℝ}
    (hF : ∀ r, 0 < r → HasDerivAt F (F' r) r) (hF' : ∀ r, 0 < r → HasDerivAt F' (F'' r) r)
    {x : E} (hx : x ≠ 0) :
    Δ (fun y : E => F ‖y‖) x
      = F'' ‖x‖ + ((Module.finrank ℝ E : ℝ) - 1) * F' ‖x‖ / ‖x‖ := by
  set r := ‖x‖ with hr_def
  have hr : 0 < r := norm_pos_iff.mpr hx
  -- first derivative near x
  let h : E → E →L[ℝ] ℝ := fun y => (F' ‖y‖ / ‖y‖) • innerSL ℝ y
  have hfd : ∀ y : E, y ≠ 0 → HasFDerivAt (fun y : E => F ‖y‖) (h y) y := by
    intro y hy
    have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have := (hF ‖y‖ hy').hasFDerivAt.comp y (hasFDerivAt_norm_of_ne hy)
    refine this.congr_fderiv ?_
    ext v
    simp [h, div_eq_mul_inv]
    ring
  have hev : fderiv ℝ (fun y : E => F ‖y‖) =ᶠ[𝓝 x] h := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (hfd y hy).fderiv
  -- derivative of h at x
  have hG : HasDerivAt (fun s => F' s / s) ((F'' r * r - F' r * 1) / r ^ 2) r :=
    (hF' r hr).div (hasDerivAt_id r) hr.ne'
  have hGc := hG.hasFDerivAt.comp x (hasFDerivAt_norm_of_ne hx)
  have hL : HasFDerivAt (fun y : E => innerSL ℝ y) (innerSL ℝ) x :=
    (innerSL ℝ).hasFDerivAt
  have hh := hGc.smul hL
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y : E => F ‖y‖)) x = _ :=
    hev.fderiv_eq.trans hh.fderiv
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hfd2]
  set b := stdOrthonormalBasis ℝ E
  have hsum1 : ∑ i, ⟪b i, b i⟫_ℝ = (Module.finrank ℝ E : ℝ) := by
    simp [b]
  have hsum2 : ∑ i, ⟪x, b i⟫_ℝ * ⟪x, b i⟫_ℝ = r ^ 2 := by
    have := b.sum_inner_mul_inner x x
    rw [real_inner_self_eq_norm_sq] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (b i) x]
  simp
  have hr0 : r ≠ 0 := hr.ne'
  refine (Finset.sum_congr rfl (g := fun i => F' r / r * ⟪b i, b i⟫_ℝ
      + (F'' r * r - F' r) / r ^ 3 * (⟪x, b i⟫_ℝ * ⟪x, b i⟫_ℝ)) fun i _ => ?_).trans ?_
  · show F' r / r * _ + r⁻¹ * _ * _ = _
    field_simp
    rw [innerSL_apply_apply]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, hsum2]
    field_simp
    ring

/-- **Static Klein–Gordon equation, radial form.** For `r > 0`,
`−(1/r) (r φ)'' + m² φ = 0` for the Yukawa potential. -/
theorem yukawa_radial_kleinGordon (g m : ℝ) {r : ℝ} (hr : 0 < r) :
    -(1 / r) * deriv (deriv fun s => s * yukawa g m s) r + m ^ 2 * yukawa g m r = 0 := by
  have hev : (fun s => s * yukawa g m s) =ᶠ[𝓝 r] fun s => g / (4 * π) * Real.exp (-(m * s)) := by
    filter_upwards [lt_mem_nhds hr] with s hs using mul_yukawa g m hs.ne'
  have hd : ∀ s, HasDerivAt (fun s => g / (4 * π) * Real.exp (-(m * s)))
      (g / (4 * π) * (Real.exp (-(m * s)) * -(m * 1))) s := fun s =>
    (((hasDerivAt_id s).const_mul m).neg.exp).const_mul _
  have hdd : HasDerivAt (fun s => g / (4 * π) * (Real.exp (-(m * s)) * -(m * 1)))
      (g / (4 * π) * ((Real.exp (-(m * r)) * -(m * 1)) * -(m * 1))) r :=
    ((((hasDerivAt_id r).const_mul m).neg.exp).mul_const _).const_mul _
  have hev2 : deriv (fun s => s * yukawa g m s) =ᶠ[𝓝 r]
      fun s => g / (4 * π) * (Real.exp (-(m * s)) * -(m * 1)) := by
    filter_upwards [hev.eventuallyEq_nhds] with s hs
    rw [hs.deriv_eq, (hd s).deriv]
  rw [hev2.deriv_eq, hdd.deriv]
  unfold yukawa
  field_simp
  ring

/-- **Static Klein–Gordon equation in `ℝ³`.** For `x ≠ 0` in three-dimensional Euclidean
space, `−Δφ + m² φ = 0` for `φ(x) = yukawa g m ‖x‖`. -/
theorem yukawa_laplacian_kleinGordon (g m : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    -Δ (fun y : EuclideanSpace ℝ (Fin 3) => yukawa g m ‖y‖) x + m ^ 2 * yukawa g m ‖x‖ = 0 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [laplacian_radial (fun r hr => yukawa_hasDerivAt g m hr)
    (fun r hr => yukawa_deriv_hasDerivAt g m hr) hx, finrank_euclideanSpace_fin]
  unfold yukawa
  field_simp
  ring

/-- **Flux condition.** `−4π r² φ'(r) → g` as `r → 0⁺`: the point source has strength `g`. -/
theorem yukawa_flux_tendsto (g m : ℝ) :
    Tendsto (fun r => -(4 * π * r ^ 2) * deriv (yukawa g m) r) (𝓝[>] 0) (𝓝 g) := by
  have hc : Continuous fun r : ℝ => g * Real.exp (-(m * r)) * (1 + m * r) := by fun_prop
  have h0 : g * Real.exp (-(m * 0)) * (1 + m * 0) = g := by simp
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [h0] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [(yukawa_hasDerivAt g m hr).deriv]
  field_simp

/-- **Coulomb limit.** A massless boson gives the Coulomb potential `g / (4π r)`. -/
theorem yukawa_zero_mass (g r : ℝ) : yukawa g 0 r = g / (4 * π * r) := by
  simp [yukawa]

/-- **Range `1/m`.** For `m > 0` and `r > 0`, going out by one range `1/m` multiplies
`r φ(r)` by `e^{−1}`. -/
theorem yukawa_range (g : ℝ) {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    (r + 1 / m) * yukawa g m (r + 1 / m) = Real.exp (-1) * (r * yukawa g m r) := by
  rw [mul_yukawa g m (by positivity), mul_yukawa g m hr.ne']
  have : -(m * (r + 1 / m)) = -(m * r) + -1 := by field_simp; ring
  rw [this, Real.exp_add]; ring

/-- For `m > 0`, `r φ(r) = (g/4π) e^{−m r}` decays to zero as `r → ∞`. -/
theorem tendsto_mul_yukawa (g : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun r => r * yukawa g m r) atTop (𝓝 0) := by
  have h : Tendsto (fun r => g / (4 * π) * Real.exp (-(m * r))) atTop (𝓝 (g / (4 * π) * 0)) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hm))).const_mul _
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact (mul_yukawa g m hr.ne').symm

/-- For `m > 0`, the Yukawa potential vanishes at infinity. -/
theorem tendsto_yukawa (g : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (yukawa g m) atTop (𝓝 0) := by
  have := (tendsto_mul_yukawa g hm).mul tendsto_inv_atTop_zero
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  field_simp

/-- **Uniqueness up to scale.** Let `m > 0` and let `φ` be such that, on `r > 0`, `u = r φ`
has derivative `v` and `v` has derivative `m² u` (so `u'' = m² u`). If `φ(r) → 0` as
`r → ∞`, then `φ = yukawa g m` on `r > 0` for some strength `g`. -/
theorem yukawa_unique {m : ℝ} (hm : 0 < m) {φ v : ℝ → ℝ}
    (hu : ∀ r, 0 < r → HasDerivAt (fun s => s * φ s) (v r) r)
    (hv : ∀ r, 0 < r → HasDerivAt v (m ^ 2 * (r * φ r)) r)
    (hlim : Tendsto φ atTop (𝓝 0)) :
    ∃ g : ℝ, ∀ r, 0 < r → φ r = yukawa g m r := by
  -- p = u' + m u grows like e^{mr}, q = u' − m u decays like e^{−mr}
  have hconst : ∀ (k : ℝ → ℝ), (∀ s, 0 < s → HasDerivAt k 0 s) →
      ∀ s, 0 < s → k s = k 1 := by
    intro k hk s hs
    exact (isOpen_Ioi (a := (0:ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (hk t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hk t ht).deriv) hs (show (0:ℝ) < 1 by norm_num)
  have hP : ∀ s, 0 < s → HasDerivAt (fun t => (v t + m * (t * φ t)) * Real.exp (-(m * t))) 0 s := by
    intro s hs
    exact (((hv s hs).add ((hu s hs).const_mul m)).mul
      (((hasDerivAt_id s).const_mul m).neg.exp)).congr_deriv (by simp; ring)
  have hQ : ∀ s, 0 < s → HasDerivAt (fun t => (v t - m * (t * φ t)) * Real.exp (m * t)) 0 s := by
    intro s hs
    exact (((hv s hs).sub ((hu s hs).const_mul m)).mul
      (((hasDerivAt_id s).const_mul m).exp)).congr_deriv (by simp; ring)
  set A := (v 1 + m * (1 * φ 1)) * Real.exp (-(m * 1))
  set B := (v 1 - m * (1 * φ 1)) * Real.exp (m * 1)
  have hp : ∀ s, 0 < s → v s + m * (s * φ s) = A * Real.exp (m * s) := by
    intro s hs
    have := hconst _ hP s hs
    change _ = A at this
    rw [← this, mul_assoc, ← Real.exp_add]; simp
  have hq : ∀ s, 0 < s → v s - m * (s * φ s) = B * Real.exp (-(m * s)) := by
    intro s hs
    have := hconst _ hQ s hs
    change _ = B at this
    rw [← this, mul_assoc, ← Real.exp_add]; simp
  -- decay forces A = 0
  have hA : A = 0 := by
    by_contra hA0
    have hqlim : Tendsto (fun s => B * Real.exp (-(m * s)) * s⁻¹) atTop (𝓝 (B * 0 * 0)) :=
      ((Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hm))).const_mul B).mul
        tendsto_inv_atTop_zero
    have hplim : Tendsto (fun s => 2 * m * φ s + B * Real.exp (-(m * s)) * s⁻¹) atTop
        (𝓝 (2 * m * 0 + B * 0 * 0)) := (hlim.const_mul _).add hqlim
    simp only [mul_zero, add_zero] at hplim
    have hpos : 0 < |A| * m := mul_pos (abs_pos.mpr hA0) hm
    obtain ⟨s, hs⟩ := ((hplim.eventually (Metric.ball_mem_nhds 0 hpos)).and
      (eventually_gt_atTop 0)).exists
    obtain ⟨hball, hs0⟩ := hs
    rw [Real.dist_eq, sub_zero] at hball
    have heq : 2 * m * φ s + B * Real.exp (-(m * s)) * s⁻¹ = A * Real.exp (m * s) * s⁻¹ := by
      have h1 := hp s hs0; have h2 := hq s hs0
      field_simp
      linarith
    rw [heq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hs0)] at hball
    have hexp : m * s < Real.exp (m * s) := by
      have := Real.add_one_le_exp (m * s); linarith
    have : |A| * m ≤ |A| * Real.exp (m * s) * s⁻¹ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg A)
      rw [le_mul_inv_iff₀ hs0]; exact hexp.le
    linarith
  refine ⟨-(2 * π * B / m), fun r hr => ?_⟩
  have h1 := hp r hr; have h2 := hq r hr
  rw [hA, zero_mul] at h1
  have hu' : 2 * m * (r * φ r) = -(B * Real.exp (-(m * r))) := by linarith
  clear_value A B
  unfold yukawa
  have hr0 : r ≠ 0 := hr.ne'
  have hm0 : m ≠ 0 := hm.ne'
  field_simp
  linear_combination 2 * hu'

end Coelestis.NuclearPhysics
