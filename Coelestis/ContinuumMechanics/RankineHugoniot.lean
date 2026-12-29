import Mathlib
import Stoodfast.Fields.Fluids.Compressible

/-!
# FL-09 · Rankine–Hugoniot jump condition for a scalar conservation law (proof)

Proof of the statements in `CoelestisStatements/ContinuumMechanics/RankineHugoniot.lean`, under the
same names: for a profile glued from `C¹` classical solutions `uL`, `uR` of `u_t + f(u)_x = 0` along
the line `x = s t`, the weak residual equals `∫ φ(t, s t) (s [u] − [f(u)]) dt` (FL-09.1), so the profile
is a weak solution iff `s [u] = [f(u)]` along the shock (FL-09.2).

Proof sketch:
1. Shear coordinates `x = y + s t` straighten the shock to `y = 0`. With `ψ(t, y) = φ(t, y + s t)`, on
   each side the weak integrand `u φ_t + f(u) φ_x` equals `∂_t (u ψ) + ∂_y ((f(u) − s u) ψ)`, because
   `u` solves the equation classically there.
2. On each half-plane, Fubini and the fundamental theorem of calculus in `t` kill the `∂_t` term
   (compact support), and the fundamental theorem of calculus in `y` turns the `∂_y` term into the
   boundary value `(f(u) − s u) ψ` at `y = 0`, with sign `+` from the left and `−` from the right.
3. The sum is `∫ φ(t, s t) ((f(u⁻) − s u⁻) − (f(u⁺) − s u⁺)) dt`, which is FL-09.1.
4. For FL-09.2, the reverse direction is immediate. For the forward direction take
   `φ(t, x) = ψ(t) χ(x − s t)` with `χ` a smooth bump equal to `1` at `0`: then
   `∫ ψ(t) · (jump defect)(t) dt = 0` for every smooth compactly supported `ψ`, so the continuous jump
   defect vanishes almost everywhere (Mathlib `ae_eq_zero_of_integral_contDiff_smul_eq_zero`), hence
   everywhere.

Uses only Mathlib (improper-integral FTC, Fubini, `ContDiffBump`, the fundamental lemma of the
calculus of variations). Catalogue id FL-09 (propositions FL-09.1, FL-09.2).
-/

namespace Coelestis.ContinuumMechanics

open MeasureTheory Set Filter Function Topology
open scoped ContDiff

/-- `u` is a weak solution of `u_t + f(u)_x = 0` on the `(t, x)`-plane: for every smooth
compactly supported test function `φ(t, x)`, `∫∫ (u φ_t + f(u) φ_x) dx dt = 0`. -/
def IsWeakSolution (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
    ∫ t, ∫ x, (u t x * deriv (fun τ => φ τ x) t + f (u t x) * deriv (φ t) x) = 0

/-- The function equal to `uL` left of the line `x = s t` and to `uR` on and right of it. -/
noncomputable def shockProfile (s : ℝ) (uL uR : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x < s * t then uL t x else uR t x

/-- The Burgers flux `f(u) = u²/2`. -/
noncomputable def burgers (u : ℝ) : ℝ := u ^ 2 / 2

/-- The constant state `c` on the whole plane. -/
def const2 (c : ℝ) : ℝ → ℝ → ℝ := fun _ _ => c

/-- The function equal to `uL` left of the curve `x = σ(t)` and to `uR` on and right of it. -/
noncomputable def curvedProfile {α : Type*} (σ : ℝ → ℝ) (uL uR : ℝ → ℝ → α) (t x : ℝ) : α :=
  if x < σ t then uL t x else uR t x

/-- `u` is a weak solution of the system `u_t + f(u)_x = 0`: every component satisfies the weak
form against every smooth compactly supported test function `φ(t, x)`. -/
def IsWeakSolutionSystem {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (u : ℝ → ℝ → Fin n → ℝ) :
    Prop :=
  ∀ i : Fin n, ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
    ∫ t, ∫ x, (u t x i * deriv (fun τ => φ τ x) t + f (u t x) i * deriv (φ t) x) = 0

/-- Perfect-gas pressure `p = (γ − 1)(E − (ρw)²/(2ρ))` of the conserved state `q = (ρ, ρw, E)`. -/
noncomputable def eulerPressure (γ : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (q 2 - q 1 ^ 2 / (2 * q 0))

/-- Flux of the one-dimensional Euler equations in conserved variables `q = (ρ, ρw, E)`:
`(ρw, (ρw)²/ρ + p, (E + p) ρw/ρ)`. -/
noncomputable def eulerFlux (γ : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 1, q 1 ^ 2 / q 0 + eulerPressure γ q, (q 2 + eulerPressure γ q) * q 1 / q 0]

/-! ### Generic lemmas -/

private lemma hasCompactSupport_section_fst {g : ℝ × ℝ → ℝ} (hg : HasCompactSupport g) (y : ℝ) :
    HasCompactSupport (fun t => g (t, y)) := by
  refine HasCompactSupport.intro (hg.isCompact.image continuous_fst) ?_
  intro t ht
  by_contra hne
  exact ht ⟨(t, y), subset_tsupport _ hne, rfl⟩

private lemma hasCompactSupport_section_snd {g : ℝ × ℝ → ℝ} (hg : HasCompactSupport g) (t : ℝ) :
    HasCompactSupport (fun y => g (t, y)) := by
  refine HasCompactSupport.intro (hg.isCompact.image continuous_snd) ?_
  intro y hy
  by_contra hne
  exact hy ⟨(t, y), subset_tsupport _ hne, rfl⟩

private lemma integrable_prod_restrict {g : ℝ × ℝ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g)
    (S : Set ℝ) : Integrable g ((volume : Measure ℝ).prod (volume.restrict S)) :=
  (hc.integrable_of_hasCompactSupport hs).mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self)

/-- The `t`-derivative term integrates to zero over any `y`-set (Fubini, then the fundamental
theorem of calculus in `t`). -/
private lemma integral_partial_t_eq_zero {A At : ℝ → ℝ → ℝ}
    (hA : ∀ t y, HasDerivAt (fun τ => A τ y) (At t y) t)
    (hAc : Continuous (uncurry A)) (hAs : HasCompactSupport (uncurry A))
    (hAtc : Continuous (uncurry At)) (hAts : HasCompactSupport (uncurry At)) (S : Set ℝ) :
    ∫ t, ∫ y in S, At t y = 0 := by
  rw [integral_integral_swap (integrable_prod_restrict hAtc hAts S)]
  have h0 : ∀ y, ∫ t, At t y = 0 := fun y =>
    integral_eq_zero_of_hasDerivAt_of_integrable (fun t => hA t y)
      ((hAtc.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (hasCompactSupport_section_fst hAts y))
      ((hAc.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (hasCompactSupport_section_fst hAs y))
  simp [h0]

private lemma integral_Iio_partial_y {B By : ℝ → ℝ → ℝ}
    (hB : ∀ t y, HasDerivAt (B t) (By t y) y)
    (hBc : Continuous (uncurry B)) (hBs : HasCompactSupport (uncurry B))
    (hByc : Continuous (uncurry By)) (hBys : HasCompactSupport (uncurry By)) (t : ℝ) :
    ∫ y in Iio 0, By t y = B t 0 := by
  rw [← integral_Iic_eq_integral_Iio]
  have hc : Continuous (B t) := hBc.comp (continuous_const.prodMk continuous_id)
  have h := integral_Iic_of_hasDerivAt_of_tendsto (f := B t) (f' := By t) (a := 0) (m := 0)
    hc.continuousWithinAt (fun y _ => hB t y)
    ((hByc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (hasCompactSupport_section_snd hBys t)).integrableOn
    ((hasCompactSupport_section_snd hBs t).is_zero_at_infty.mono_left atBot_le_cocompact)
  simpa using h

private lemma integral_Ioi_partial_y {B By : ℝ → ℝ → ℝ}
    (hB : ∀ t y, HasDerivAt (B t) (By t y) y)
    (hBc : Continuous (uncurry B)) (hBs : HasCompactSupport (uncurry B))
    (hByc : Continuous (uncurry By)) (hBys : HasCompactSupport (uncurry By)) (t : ℝ) :
    ∫ y in Ioi 0, By t y = - B t 0 := by
  have hc : Continuous (B t) := hBc.comp (continuous_const.prodMk continuous_id)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := B t) (f' := By t) (a := 0) (m := 0)
    hc.continuousWithinAt (fun y _ => hB t y)
    ((hByc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (hasCompactSupport_section_snd hBys t)).integrableOn
    ((hasCompactSupport_section_snd hBs t).is_zero_at_infty.mono_left atTop_le_cocompact)
  simpa using h

private lemma integrable_section_snd {g : ℝ × ℝ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g)
    (t : ℝ) : Integrable (fun y => g (t, y)) :=
  (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (hasCompactSupport_section_snd hs t)

private lemma integrable_section_fst {g : ℝ × ℝ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g)
    (y : ℝ) : Integrable (fun t => g (t, y)) :=
  (hc.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    (hasCompactSupport_section_fst hs y)

/-- Divergence theorem on the lower half-plane `y < 0` for compactly supported `C¹` data. -/
private lemma integral_div_Iio {A At B By : ℝ → ℝ → ℝ}
    (hA : ∀ t y, HasDerivAt (fun τ => A τ y) (At t y) t)
    (hB : ∀ t y, HasDerivAt (B t) (By t y) y)
    (hAc : Continuous (uncurry A)) (hAs : HasCompactSupport (uncurry A))
    (hAtc : Continuous (uncurry At)) (hAts : HasCompactSupport (uncurry At))
    (hBc : Continuous (uncurry B)) (hBs : HasCompactSupport (uncurry B))
    (hByc : Continuous (uncurry By)) (hBys : HasCompactSupport (uncurry By)) :
    ∫ t, ∫ y in Iio 0, (At t y + By t y) = ∫ t, B t 0 := by
  have e : ∀ t, ∫ y in Iio 0, (At t y + By t y) =
      (∫ y in Iio 0, At t y) + ∫ y in Iio 0, By t y := fun t =>
    integral_add (f := fun y => At t y) (g := fun y => By t y)
      (integrable_section_snd hAtc hAts t).integrableOn
      (integrable_section_snd hByc hBys t).integrableOn
  rw [integral_congr_ae (ae_of_all _ e),
    integral_add (f := fun t => ∫ y in Iio 0, At t y) (g := fun t => ∫ y in Iio 0, By t y)
      (integrable_prod_restrict hAtc hAts _).integral_prod_left
      (integrable_prod_restrict hByc hBys _).integral_prod_left,
    integral_partial_t_eq_zero hA hAc hAs hAtc hAts, zero_add]
  exact integral_congr_ae (ae_of_all _ (integral_Iio_partial_y hB hBc hBs hByc hBys))

/-- Divergence theorem on the upper half-plane `y > 0` for compactly supported `C¹` data. -/
private lemma integral_div_Ioi {A At B By : ℝ → ℝ → ℝ}
    (hA : ∀ t y, HasDerivAt (fun τ => A τ y) (At t y) t)
    (hB : ∀ t y, HasDerivAt (B t) (By t y) y)
    (hAc : Continuous (uncurry A)) (hAs : HasCompactSupport (uncurry A))
    (hAtc : Continuous (uncurry At)) (hAts : HasCompactSupport (uncurry At))
    (hBc : Continuous (uncurry B)) (hBs : HasCompactSupport (uncurry B))
    (hByc : Continuous (uncurry By)) (hBys : HasCompactSupport (uncurry By)) :
    ∫ t, ∫ y in Ioi 0, (At t y + By t y) = - ∫ t, B t 0 := by
  have e : ∀ t, ∫ y in Ioi 0, (At t y + By t y) =
      (∫ y in Ioi 0, At t y) + ∫ y in Ioi 0, By t y := fun t =>
    integral_add (f := fun y => At t y) (g := fun y => By t y)
      (integrable_section_snd hAtc hAts t).integrableOn
      (integrable_section_snd hByc hBys t).integrableOn
  rw [integral_congr_ae (ae_of_all _ e),
    integral_add (f := fun t => ∫ y in Ioi 0, At t y) (g := fun t => ∫ y in Ioi 0, By t y)
      (integrable_prod_restrict hAtc hAts _).integral_prod_left
      (integrable_prod_restrict hByc hBys _).integral_prod_left,
    integral_partial_t_eq_zero hA hAc hAs hAtc hAts, zero_add, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ (integral_Ioi_partial_y hB hBc hBs hByc hBys))

/-! ### Straightening the shock line -/

/-- The shear `(t, y) ↦ (t, y + s t)`, which maps the line `y = 0` onto the shock line `x = s t`. -/
private def shear (s : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1, p.2 + s * p.1)
  invFun p := (p.1, p.2 - s * p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] private lemma shear_apply (s : ℝ) (p : ℝ × ℝ) : shear s p = (p.1, p.2 + s * p.1) := rfl

private lemma hasDerivAt_shear_t {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (s y t : ℝ) :
    HasDerivAt (fun τ => g (shear s (τ, y))) (fderiv ℝ g (shear s (t, y)) (1, s)) t := by
  have h : HasDerivAt (fun τ : ℝ => shear s (τ, y)) ((1 : ℝ), s) t := by
    simpa using (hasDerivAt_id t).prodMk (((hasDerivAt_id t).const_mul s).const_add y)
  exact (hg _).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_shear_y {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (s t y : ℝ) :
    HasDerivAt (fun z => g (shear s (t, z))) (fderiv ℝ g (shear s (t, y)) (0, 1)) y := by
  have h : HasDerivAt (fun z : ℝ => shear s (t, z)) ((0 : ℝ), (1 : ℝ)) y := by
    simpa using (hasDerivAt_const y t).prodMk ((hasDerivAt_id y).add_const (s * t))
  exact (hg _).hasFDerivAt.comp_hasDerivAt y h

private lemma deriv_fst_eq {u : ℝ → ℝ → ℝ} (hu : Differentiable ℝ (uncurry u)) (t x : ℝ) :
    deriv (fun τ => u τ x) t = fderiv ℝ (uncurry u) (t, x) (1, 0) := by
  have h : HasDerivAt (fun τ : ℝ => (τ, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hu _).hasFDerivAt.comp_hasDerivAt t h).deriv

private lemma deriv_snd_eq {u : ℝ → ℝ → ℝ} (hu : Differentiable ℝ (uncurry u)) (t x : ℝ) :
    deriv (u t) x = fderiv ℝ (uncurry u) (t, x) (0, 1) := by
  have h : HasDerivAt (fun y : ℝ => (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact ((hu _).hasFDerivAt.comp_hasDerivAt x h).deriv

private lemma clm_one_s (L : ℝ × ℝ →L[ℝ] ℝ) (s : ℝ) : L (1, s) = L (1, 0) + s * L (0, 1) := by
  have : ((1 : ℝ), s) = ((1 : ℝ), (0 : ℝ)) + s • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [this, map_add, map_smul, smul_eq_mul]

/-- `t`-derivative (along the shock) of `g Φ` in sheared coordinates. -/
private noncomputable def AtQ (s : ℝ) (g Φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ g q (1, s) * Φ q + g q * fderiv ℝ Φ q (1, s)

/-- `y`-derivative of the relative flux `(f(g) - s g) Φ` in sheared coordinates. -/
private noncomputable def ByQ (f : ℝ → ℝ) (s : ℝ) (g Φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (deriv f (g q) - s) * fderiv ℝ g q (0, 1) * Φ q + (f (g q) - s * g q) * fderiv ℝ Φ q (0, 1)

/-- The relative flux `(f(g) - s g) Φ` through the shock line. -/
private noncomputable def BQ (f : ℝ → ℝ) (s : ℝ) (g Φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (f (g q) - s * g q) * Φ q

private lemma side_facts (f : ℝ → ℝ) (s : ℝ) (g Φ : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hΦ : ContDiff ℝ 1 Φ) (hΦs : HasCompactSupport Φ) :
    Continuous (AtQ s g Φ + ByQ f s g Φ) ∧ HasCompactSupport (AtQ s g Φ + ByQ f s g Φ) ∧
    Continuous (BQ f s g Φ) ∧ HasCompactSupport (BQ f s g Φ) ∧
    (∫ t, ∫ y in Iio 0, (AtQ s g Φ (shear s (t, y)) + ByQ f s g Φ (shear s (t, y))) =
      ∫ t, BQ f s g Φ (shear s (t, 0))) ∧
    (∫ t, ∫ y in Ioi 0, (AtQ s g Φ (shear s (t, y)) + ByQ f s g Φ (shear s (t, y))) =
      - ∫ t, BQ f s g Φ (shear s (t, 0))) := by
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hgc := hg.continuous
  have hΦc := hΦ.continuous
  have hfc := hf.continuous
  have hf'c : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdg : ∀ v, Continuous fun q => fderiv ℝ g q v := fun v =>
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdΦ : ∀ v, Continuous fun q => fderiv ℝ Φ q v := fun v =>
    (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cAt : Continuous (AtQ s g Φ) := ((hdg _).mul hΦc).add (hgc.mul (hdΦ _))
  have sAt : HasCompactSupport (AtQ s g Φ) := by
    have e : AtQ s g Φ = (fun q => fderiv ℝ g q (1, s)) * Φ + g * (fun q => fderiv ℝ Φ q (1, s)) :=
      by funext q; simp [AtQ]
    rw [e]
    exact (hΦs.mul_left).add ((hΦs.fderiv_apply (𝕜 := ℝ) (1, s)).mul_left)
  have cBy : Continuous (ByQ f s g Φ) :=
    (((hf'c.comp hgc).sub continuous_const).mul (hdg _) |>.mul hΦc).add
      (((hfc.comp hgc).sub (continuous_const.mul hgc)).mul (hdΦ _))
  have sBy : HasCompactSupport (ByQ f s g Φ) := by
    have e : ByQ f s g Φ = (fun q => (deriv f (g q) - s) * fderiv ℝ g q (0, 1)) * Φ +
        (fun q => f (g q) - s * g q) * (fun q => fderiv ℝ Φ q (0, 1)) := by funext q; simp [ByQ]
    rw [e]
    exact (hΦs.mul_left).add ((hΦs.fderiv_apply (𝕜 := ℝ) (0, 1)).mul_left)
  have cB : Continuous (BQ f s g Φ) := ((hfc.comp hgc).sub (continuous_const.mul hgc)).mul hΦc
  have sB : HasCompactSupport (BQ f s g Φ) := by
    have e : BQ f s g Φ = (fun q => f (g q) - s * g q) * Φ := by funext q; simp [BQ]
    rw [e]; exact hΦs.mul_left
  have cA : Continuous (g * Φ) := hgc.mul hΦc
  have sA : HasCompactSupport (g * Φ) := hΦs.mul_left
  have emb := (shear s).isClosedEmbedding
  have hA : ∀ t y, HasDerivAt (fun τ => (g * Φ) (shear s (τ, y))) (AtQ s g Φ (shear s (t, y))) t :=
    fun t y => (hasDerivAt_shear_t hgd s y t).mul (hasDerivAt_shear_t hΦd s y t)
  have hB : ∀ t y, HasDerivAt (fun z => BQ f s g Φ (shear s (t, z)))
      (ByQ f s g Φ (shear s (t, y))) y := by
    intro t y
    have h := (((hfd _).hasDerivAt.comp y (hasDerivAt_shear_y hgd s t y)).sub
      ((hasDerivAt_shear_y hgd s t y).const_mul s)).mul (hasDerivAt_shear_y hΦd s t y)
    refine HasDerivAt.congr_deriv (f := fun z => BQ f s g Φ (shear s (t, z))) h ?_
    simp only [ByQ, Function.comp_apply, Pi.sub_apply]
    ring
  refine ⟨cAt.add cBy, sAt.add sBy, cB, sB, ?_, ?_⟩
  · exact integral_div_Iio (A := fun t y => (g * Φ) (shear s (t, y)))
      (At := fun t y => AtQ s g Φ (shear s (t, y))) (B := fun t y => BQ f s g Φ (shear s (t, y)))
      (By := fun t y => ByQ f s g Φ (shear s (t, y))) hA hB
      (cA.comp (shear s).continuous) (sA.comp_isClosedEmbedding emb)
      (cAt.comp (shear s).continuous) (sAt.comp_isClosedEmbedding emb)
      (cB.comp (shear s).continuous) (sB.comp_isClosedEmbedding emb)
      (cBy.comp (shear s).continuous) (sBy.comp_isClosedEmbedding emb)
  · exact integral_div_Ioi (A := fun t y => (g * Φ) (shear s (t, y)))
      (At := fun t y => AtQ s g Φ (shear s (t, y))) (B := fun t y => BQ f s g Φ (shear s (t, y)))
      (By := fun t y => ByQ f s g Φ (shear s (t, y))) hA hB
      (cA.comp (shear s).continuous) (sA.comp_isClosedEmbedding emb)
      (cAt.comp (shear s).continuous) (sAt.comp_isClosedEmbedding emb)
      (cB.comp (shear s).continuous) (sB.comp_isClosedEmbedding emb)
      (cBy.comp (shear s).continuous) (sBy.comp_isClosedEmbedding emb)


/-- Away from the shock, a classical solution turns the weak integrand into a divergence. -/
private lemma integrand_eq_div (f : ℝ → ℝ) (s : ℝ) (u φ : ℝ → ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hu : ContDiff ℝ 1 (uncurry u)) (hφ : ContDiff ℝ 1 (uncurry φ)) (t x : ℝ)
    (hpde : deriv (fun τ => u τ x) t + deriv (fun y => f (u t y)) x = 0) :
    u t x * deriv (fun τ => φ τ x) t + f (u t x) * deriv (φ t) x =
      AtQ s (uncurry u) (uncurry φ) (t, x) + ByQ f s (uncurry u) (uncurry φ) (t, x) := by
  have hud : Differentiable ℝ (uncurry u) := hu.differentiable one_ne_zero
  have hφd : Differentiable ℝ (uncurry φ) := hφ.differentiable one_ne_zero
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hchain : deriv (fun y => f (u t y)) x =
      deriv f (u t x) * fderiv ℝ (uncurry u) (t, x) (0, 1) := by
    have h : HasDerivAt (u t) (fderiv ℝ (uncurry u) (t, x) (0, 1)) x := by
      rw [← deriv_snd_eq hud]
      exact ((hud.comp (differentiable_const t |>.prodMk differentiable_id)) x).hasDerivAt
    exact ((hfd _).hasDerivAt.comp x h).deriv
  rw [deriv_fst_eq hud, hchain] at hpde
  rw [deriv_fst_eq hφd, deriv_snd_eq hφd]
  simp only [AtQ, ByQ]
  rw [clm_one_s (fderiv ℝ (uncurry u) (t, x)) s, clm_one_s (fderiv ℝ (uncurry φ) (t, x)) s]
  simp only [uncurry_apply_pair]
  linear_combination (-(φ t x)) * hpde

/-- **Weak residual of a shock profile** (FL-09.1). If `uL` and `uR` are `C¹` classical solutions
of `u_t + f(u)_x = 0` on the left and right of the line `x = s t`, then for every `C¹` compactly
supported test function `φ` the weak residual of the glued profile is the integral along the shock of
`φ` times the jump defect `s (u⁺ − u⁻) − (f(u⁺) − f(u⁻))`. -/
theorem shock_weak_residual (f : ℝ → ℝ) (s : ℝ) (uL uR : ℝ → ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (huL : ContDiff ℝ 1 (uncurry uL)) (huR : ContDiff ℝ 1 (uncurry uR))
    (hL : ∀ t x, x < s * t → deriv (fun τ => uL τ x) t + deriv (fun y => f (uL t y)) x = 0)
    (hR : ∀ t x, s * t < x → deriv (fun τ => uR τ x) t + deriv (fun y => f (uR t y)) x = 0)
    (φ : ℝ → ℝ → ℝ) (hφ : ContDiff ℝ 1 (uncurry φ)) (hφs : HasCompactSupport (uncurry φ)) :
    ∫ t, ∫ x, (shockProfile s uL uR t x * deriv (fun τ => φ τ x) t +
        f (shockProfile s uL uR t x) * deriv (φ t) x) =
      ∫ t, φ t (s * t) * (s * (uR t (s * t) - uL t (s * t)) -
        (f (uR t (s * t)) - f (uL t (s * t)))) := by
  obtain ⟨cL, sL, cBL, sBL, intL, -⟩ := side_facts f s (uncurry uL) (uncurry φ) hf huL hφ hφs
  obtain ⟨cR, sR, cBR, sBR, -, intR⟩ := side_facts f s (uncurry uR) (uncurry φ) hf huR hφ hφs
  have emb := (shear s).isClosedEmbedding
  set G : ℝ → ℝ → ℝ := fun t x => shockProfile s uL uR t x * deriv (fun τ => φ τ x) t +
    f (shockProfile s uL uR t x) * deriv (φ t) x with hG
  set DL := AtQ s (uncurry uL) (uncurry φ) + ByQ f s (uncurry uL) (uncurry φ) with hDL
  set DR := AtQ s (uncurry uR) (uncurry φ) + ByQ f s (uncurry uR) (uncurry φ) with hDR
  have inner : ∀ t, ∫ x, G t x =
      (∫ y in Iio 0, DL (shear s (t, y))) + ∫ y in Ioi 0, DR (shear s (t, y)) := by
    intro t
    rw [← integral_add_right_eq_self (fun x => G t x) (s * t)]
    have hLeq : EqOn (fun y => G t (y + s * t)) (fun y => DL (shear s (t, y))) (Iio 0) := by
      intro y hy
      have hlt : y + s * t < s * t := by simpa using (hy : y < 0)
      simp only [hG, shockProfile, hlt, ↓reduceIte, hDL, Pi.add_apply, shear_apply]
      exact integrand_eq_div f s uL φ hf huL hφ t _ (hL t _ hlt)
    have hReq : EqOn (fun y => G t (y + s * t)) (fun y => DR (shear s (t, y))) (Ioi 0) := by
      intro y hy
      have hgt : s * t < y + s * t := by simpa using (hy : 0 < y)
      simp only [hG, shockProfile, not_lt.2 hgt.le, ↓reduceIte, hDR, Pi.add_apply, shear_apply]
      exact integrand_eq_div f s uR φ hf huR hφ t _ (hR t _ hgt)
    have iL : IntegrableOn (fun y => G t (y + s * t)) (Iio 0) :=
      (integrable_section_snd (cL.comp (shear s).continuous) (sL.comp_isClosedEmbedding emb)
        t).integrableOn.congr_fun hLeq.symm measurableSet_Iio
    have iR : IntegrableOn (fun y => G t (y + s * t)) (Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2
        ((integrable_section_snd (cR.comp (shear s).continuous) (sR.comp_isClosedEmbedding emb)
          t).integrableOn.congr_fun hReq.symm measurableSet_Ioi)
    have hint : Integrable (fun y => G t (y + s * t)) := by
      rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
      exact iL.union iR
    rw [← integral_add_compl measurableSet_Iio hint, compl_Iio, integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Iio hLeq, setIntegral_congr_fun measurableSet_Ioi hReq]
  rw [integral_congr_ae (ae_of_all _ inner)]
  rw [integral_add (f := fun t => ∫ y in Iio 0, DL (shear s (t, y)))
      (g := fun t => ∫ y in Ioi 0, DR (shear s (t, y)))
      (integrable_prod_restrict (cL.comp (shear s).continuous)
        (sL.comp_isClosedEmbedding emb) _).integral_prod_left
      (integrable_prod_restrict (cR.comp (shear s).continuous)
        (sR.comp_isClosedEmbedding emb) _).integral_prod_left]
  simp only [hDL, hDR, Pi.add_apply]
  rw [intL, intR, ← sub_eq_add_neg,
    ← integral_sub (f := fun t => BQ f s (uncurry uL) (uncurry φ) (shear s (t, 0)))
      (g := fun t => BQ f s (uncurry uR) (uncurry φ) (shear s (t, 0)))
      (integrable_section_fst (cBL.comp (shear s).continuous)
        (sBL.comp_isClosedEmbedding emb) 0)
      (integrable_section_fst (cBR.comp (shear s).continuous)
        (sBR.comp_isClosedEmbedding emb) 0)]
  congr 1
  funext t
  simp only [BQ, shear_apply, zero_add, uncurry_apply_pair]
  ring


/-- **Rankine–Hugoniot jump condition** (FL-09.2). A profile made of `C¹` classical solutions `uL`
left and `uR` right of the shock line `x = s t` is a weak solution of `u_t + f(u)_x = 0` if and only
if `s (u⁺ − u⁻) = f(u⁺) − f(u⁻)` at every point `(t, s t)` of the shock. -/
theorem rankine_hugoniot (f : ℝ → ℝ) (s : ℝ) (uL uR : ℝ → ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (huL : ContDiff ℝ 1 (uncurry uL)) (huR : ContDiff ℝ 1 (uncurry uR))
    (hL : ∀ t x, x < s * t → deriv (fun τ => uL τ x) t + deriv (fun y => f (uL t y)) x = 0)
    (hR : ∀ t x, s * t < x → deriv (fun τ => uR τ x) t + deriv (fun y => f (uR t y)) x = 0) :
    IsWeakSolution f (shockProfile s uL uR) ↔
      ∀ t, s * (uR t (s * t) - uL t (s * t)) = f (uR t (s * t)) - f (uL t (s * t)) := by
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  constructor
  · intro hweak
    set J : ℝ → ℝ := fun t => s * (uR t (s * t) - uL t (s * t)) -
      (f (uR t (s * t)) - f (uL t (s * t))) with hJ
    have hline : Continuous fun t : ℝ => (t, s * t) := by fun_prop
    have hJc : Continuous J :=
      (continuous_const.mul ((huR.continuous.comp hline).sub (huL.continuous.comp hline))).sub
        ((hf.continuous.comp (huR.continuous.comp hline)).sub
          (hf.continuous.comp (huL.continuous.comp hline)))
    have key : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ t, ψ t • J t = 0 := by
      intro ψ hψ hψs
      let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
      let φ : ℝ → ℝ → ℝ := fun t x => ψ t * χ (x - s * t)
      have hφ : ContDiff ℝ ∞ (uncurry φ) := by
        show ContDiff ℝ ∞ (fun p : ℝ × ℝ => ψ p.1 * χ (p.2 - s * p.1))
        exact (hψ.comp contDiff_fst).mul
          (χ.contDiff.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))
      have hφs : HasCompactSupport (uncurry φ) := by
        refine HasCompactSupport.intro
          ((hψs.isCompact.prod χ.hasCompactSupport.isCompact).image (shear s).continuous) ?_
        intro p hp
        by_contra hne
        apply hp
        have hne' : ψ p.1 * χ (p.2 - s * p.1) ≠ 0 := hne
        refine ⟨(p.1, p.2 - s * p.1), ⟨subset_tsupport _ (left_ne_zero_of_mul hne'),
          subset_tsupport _ (right_ne_zero_of_mul hne')⟩, ?_⟩
        simp
      have hw := hweak φ hφ hφs
      rw [shock_weak_residual f s uL uR hf huL huR hL hR φ (hφ.of_le h1) hφs] at hw
      have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
      simpa [φ, hχ0, hJ] using hw
    have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hJc.locallyIntegrable key
    have hJ0 : J = fun _ => 0 := (hJc.ae_eq_iff_eq volume continuous_const).1 hae
    intro t
    have := congrFun hJ0 t
    simp only [hJ] at this
    linarith
  · intro hRH φ hφ hφs
    rw [shock_weak_residual f s uL uR hf huL huR hL hR φ (hφ.of_le h1) hφs]
    simp [hRH]

theorem burgers_contDiff : ContDiff ℝ 1 burgers := by
  unfold burgers; fun_prop

theorem const2_contDiff (c : ℝ) : ContDiff ℝ 1 (uncurry (const2 c)) := contDiff_const

theorem const2_pde (f : ℝ → ℝ) (c : ℝ) (t x : ℝ) :
    deriv (fun τ => const2 c τ x) t + deriv (fun y => f (const2 c t y)) x = 0 := by
  simp [const2]

/-- The Burgers shock speed between constant states `a ≠ b` is `(a + b)/2`. -/
theorem burgers_shock_speed (a b s : ℝ) (hab : a ≠ b) :
    IsWeakSolution burgers (shockProfile s (const2 a) (const2 b)) ↔ s = (a + b) / 2 := by
  rw [rankine_hugoniot burgers s (const2 a) (const2 b) burgers_contDiff (const2_contDiff a)
    (const2_contDiff b) (fun t x _ => const2_pde burgers a t x) (fun t x _ => const2_pde burgers b t x)]
  simp only [const2, burgers]
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  constructor
  · intro h
    have h0 := h 0
    apply mul_left_cancel₀ hba
    linear_combination h0
  · intro h t
    rw [h]
    ring

end Coelestis.ContinuumMechanics

-- ==== appended: R-FL09-EA23-EA63 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## FL-09.5–FL-09.10 · Curved shocks, systems and the gas-dynamics shock relations

**Theory.** The Rankine–Hugoniot conditions in their general one-dimensional form: across a
curved shock `x = σ(t)` a piecewise-`C¹` profile is a weak solution of the balance law
`ρ_t + F_x = 0` iff `σ'(t) [ρ] = [F]` at every point of the shock (`[·]` = right minus left trace).
Applied componentwise this gives the conditions for a system `u_t + f(u)_x = 0`, and applied to the
one-dimensional Euler equations of a perfect gas in conserved variables `(ρ, ρw, E)`,
`p = (γ − 1)(E − (ρw)²/(2ρ))`, it gives the mass, momentum and energy balances across a normal shock
in the shock frame, `u = w − σ'`, `v = 1/ρ`, `m = ρu`: `u = m v` on both sides,
`p + m² v` continuous, and `γ/(γ − 1) p v + u²/2` continuous. With these the perfect-gas
pressure ratio `p₂/p₁ = 1 + 2γ/(γ + 1)(M₁² − 1)` of FL-09.3 follows without assuming the balances.

**Setting and assumptions** (all explicit hypotheses). The shock curve `σ` is `C¹`. Each side's
density and flux fields are `C¹` on the whole `(t, x)`-plane (one-sided `C¹` traces with a `C¹`
extension across the shock, as in FL-09.2) and satisfy the equation classically on their open side.
Weak solutions are tested against `C^∞` compactly supported `φ` with the iterated integral
`∫ t, ∫ x`, as in `IsWeakSolution`. For a system the condition is imposed on each component; the flux
fields `(t, x) ↦ f(u(t, x))ᵢ` (not `f` itself) are assumed `C¹`, so fluxes such as Euler's, which
divide by the density, are allowed. For the Euler shock relations the densities are positive on the
shock and the mass flux `m` through it is nonzero (a shock, not a contact discontinuity); `γ > 1`.

**Proof.** The straight-shock argument of FL-09.1 with the shear `(t, y) ↦ (t, y + σ(t))`: on each
side the weak integrand is `∂_t(ρψ) + ∂_y((F − σ'ρ)ψ)` in sheared coordinates, Fubini and the
fundamental theorem of calculus leave the boundary term along `y = 0`. For the converse the test
functions `ψ(t) χ(x)` (with `χ` a smooth bump equal to `1` at `σ(t₀)`) need no smoothness of `σ`
beyond `C¹`. The gas-dynamics balances are the Galilean change to the shock frame of the three
jump conditions; the energy balance is divided by `m ≠ 0`.

**Not covered.** Weak solutions on a half-plane `t > 0` with initial data, several interacting
shocks, the entropy condition (FL-16), multidimensional shocks.

Catalogue ids FL-09.5–FL-09.10. Written by Claude Opus 5.5 medium (2026-12-25).
-/

namespace Coelestis.ContinuumMechanics

open MeasureTheory Set Filter Function Topology
open scoped ContDiff

/-! ### Straightening a curved shock -/

/-- The shear `(t, y) ↦ (t, y + σ t)`, which maps the line `y = 0` onto the curve `x = σ(t)`. -/
private def cshear (σ : ℝ → ℝ) (hσc : Continuous σ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1, p.2 + σ p.1)
  invFun p := (p.1, p.2 - σ p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] private lemma cshear_apply (σ : ℝ → ℝ) (hσc : Continuous σ) (p : ℝ × ℝ) :
    cshear σ hσc p = (p.1, p.2 + σ p.1) := rfl

private lemma hasDerivAt_cshear_t {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) {σ : ℝ → ℝ}
    (hσc : Continuous σ) (hσd : Differentiable ℝ σ) (y t : ℝ) :
    HasDerivAt (fun τ => g (cshear σ hσc (τ, y)))
      (fderiv ℝ g (cshear σ hσc (t, y)) (1, deriv σ t)) t := by
  have h : HasDerivAt (fun τ : ℝ => cshear σ hσc (τ, y)) ((1 : ℝ), deriv σ t) t := by
    simpa using (hasDerivAt_id t).prodMk ((hσd t).hasDerivAt.const_add y)
  exact (hg _).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_cshear_y {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) {σ : ℝ → ℝ}
    (hσc : Continuous σ) (t y : ℝ) :
    HasDerivAt (fun z => g (cshear σ hσc (t, z))) (fderiv ℝ g (cshear σ hσc (t, y)) (0, 1)) y := by
  have h : HasDerivAt (fun z : ℝ => cshear σ hσc (t, z)) ((0 : ℝ), (1 : ℝ)) y := by
    simpa using (hasDerivAt_const y t).prodMk ((hasDerivAt_id y).add_const (σ t))
  exact (hg _).hasFDerivAt.comp_hasDerivAt y h

/-- Derivative along the shock of `ρ Φ`, written in Cartesian partials. -/
private noncomputable def AtC (σ : ℝ → ℝ) (ρ Φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (fderiv ℝ ρ q (1, 0) + deriv σ q.1 * fderiv ℝ ρ q (0, 1)) * Φ q +
    ρ q * (fderiv ℝ Φ q (1, 0) + deriv σ q.1 * fderiv ℝ Φ q (0, 1))

/-- `y`-derivative of the relative flux `(F − σ' ρ) Φ`. -/
private noncomputable def ByC (σ : ℝ → ℝ) (ρ F Φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (fderiv ℝ F q (0, 1) - deriv σ q.1 * fderiv ℝ ρ q (0, 1)) * Φ q +
    (F q - deriv σ q.1 * ρ q) * fderiv ℝ Φ q (0, 1)

/-- The relative flux `(F − σ' ρ) Φ` through the shock curve. -/
private noncomputable def BC (σ : ℝ → ℝ) (ρ F Φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (F q - deriv σ q.1 * ρ q) * Φ q

private lemma side_facts_curved (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) (hσc : Continuous σ)
    (ρ F Φ : ℝ × ℝ → ℝ) (hρ : ContDiff ℝ 1 ρ) (hF : ContDiff ℝ 1 F)
    (hΦ : ContDiff ℝ 1 Φ) (hΦs : HasCompactSupport Φ) :
    Continuous (AtC σ ρ Φ + ByC σ ρ F Φ) ∧ HasCompactSupport (AtC σ ρ Φ + ByC σ ρ F Φ) ∧
    Continuous (BC σ ρ F Φ) ∧ HasCompactSupport (BC σ ρ F Φ) ∧
    (∫ t, ∫ y in Iio 0, (AtC σ ρ Φ (cshear σ hσc (t, y)) + ByC σ ρ F Φ (cshear σ hσc (t, y)))
      = ∫ t, BC σ ρ F Φ (cshear σ hσc (t, 0))) ∧
    (∫ t, ∫ y in Ioi 0, (AtC σ ρ Φ (cshear σ hσc (t, y)) + ByC σ ρ F Φ (cshear σ hσc (t, y)))
      = - ∫ t, BC σ ρ F Φ (cshear σ hσc (t, 0))) := by
  have hρd : Differentiable ℝ ρ := hρ.differentiable one_ne_zero
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hσd : Differentiable ℝ σ := hσ.differentiable one_ne_zero
  have hρc := hρ.continuous
  have hFc := hF.continuous
  have hΦc := hΦ.continuous
  have hσ'c : Continuous fun q : ℝ × ℝ => deriv σ q.1 :=
    (hσ.continuous_deriv le_rfl).comp continuous_fst
  have hdρ : ∀ v, Continuous fun q => fderiv ℝ ρ q v := fun v =>
    (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdF : ∀ v, Continuous fun q => fderiv ℝ F q v := fun v =>
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdΦ : ∀ v, Continuous fun q => fderiv ℝ Φ q v := fun v =>
    (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cAt : Continuous (AtC σ ρ Φ) :=
    (((hdρ _).add (hσ'c.mul (hdρ _))).mul hΦc).add (hρc.mul ((hdΦ _).add (hσ'c.mul (hdΦ _))))
  have sAt : HasCompactSupport (AtC σ ρ Φ) := by
    have e : AtC σ ρ Φ =
        (fun q => fderiv ℝ ρ q (1, 0) + deriv σ q.1 * fderiv ℝ ρ q (0, 1)) * Φ +
          ρ * ((fun q => fderiv ℝ Φ q (1, 0)) +
            (fun q => deriv σ q.1) * (fun q => fderiv ℝ Φ q (0, 1))) := by
      funext q; simp [AtC]
    rw [e]
    exact hΦs.mul_left.add (((hΦs.fderiv_apply (𝕜 := ℝ) (1, 0)).add
      ((hΦs.fderiv_apply (𝕜 := ℝ) (0, 1)).mul_left)).mul_left)
  have cBy : Continuous (ByC σ ρ F Φ) :=
    (((hdF _).sub (hσ'c.mul (hdρ _))).mul hΦc).add ((hFc.sub (hσ'c.mul hρc)).mul (hdΦ _))
  have sBy : HasCompactSupport (ByC σ ρ F Φ) := by
    have e : ByC σ ρ F Φ =
        (fun q => fderiv ℝ F q (0, 1) - deriv σ q.1 * fderiv ℝ ρ q (0, 1)) * Φ +
          (fun q => F q - deriv σ q.1 * ρ q) * (fun q => fderiv ℝ Φ q (0, 1)) := by
      funext q; simp [ByC]
    rw [e]
    exact hΦs.mul_left.add ((hΦs.fderiv_apply (𝕜 := ℝ) (0, 1)).mul_left)
  have cB : Continuous (BC σ ρ F Φ) := (hFc.sub (hσ'c.mul hρc)).mul hΦc
  have sB : HasCompactSupport (BC σ ρ F Φ) := by
    have e : BC σ ρ F Φ = (fun q => F q - deriv σ q.1 * ρ q) * Φ := by funext q; simp [BC]
    rw [e]; exact hΦs.mul_left
  have cA : Continuous (ρ * Φ) := hρc.mul hΦc
  have sA : HasCompactSupport (ρ * Φ) := hΦs.mul_left
  have emb := (cshear σ hσc).isClosedEmbedding
  have hA : ∀ t y, HasDerivAt (fun τ => (ρ * Φ) (cshear σ hσc (τ, y)))
      (AtC σ ρ Φ (cshear σ hσc (t, y))) t := by
    intro t y
    refine ((hasDerivAt_cshear_t hρd hσc hσd y t).mul
      (hasDerivAt_cshear_t hΦd hσc hσd y t)).congr_deriv ?_
    rw [clm_one_s (fderiv ℝ ρ _), clm_one_s (fderiv ℝ Φ _)]
    simp only [AtC, cshear_apply]
  have hB : ∀ t y, HasDerivAt (fun z => BC σ ρ F Φ (cshear σ hσc (t, z)))
      (ByC σ ρ F Φ (cshear σ hσc (t, y))) y := by
    intro t y
    have h := ((hasDerivAt_cshear_y hFd hσc t y).sub
      ((hasDerivAt_cshear_y hρd hσc t y).const_mul (deriv σ t))).mul
        (hasDerivAt_cshear_y hΦd hσc t y)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_deriv ?_
    · simp [BC]
    · simp only [ByC, cshear_apply, Pi.sub_apply]
  refine ⟨cAt.add cBy, sAt.add sBy, cB, sB, ?_, ?_⟩
  · exact integral_div_Iio (A := fun t y => (ρ * Φ) (cshear σ hσc (t, y)))
      (At := fun t y => AtC σ ρ Φ (cshear σ hσc (t, y)))
      (B := fun t y => BC σ ρ F Φ (cshear σ hσc (t, y)))
      (By := fun t y => ByC σ ρ F Φ (cshear σ hσc (t, y))) hA hB
      (cA.comp (cshear σ hσc).continuous) (sA.comp_isClosedEmbedding emb)
      (cAt.comp (cshear σ hσc).continuous) (sAt.comp_isClosedEmbedding emb)
      (cB.comp (cshear σ hσc).continuous) (sB.comp_isClosedEmbedding emb)
      (cBy.comp (cshear σ hσc).continuous) (sBy.comp_isClosedEmbedding emb)
  · exact integral_div_Ioi (A := fun t y => (ρ * Φ) (cshear σ hσc (t, y)))
      (At := fun t y => AtC σ ρ Φ (cshear σ hσc (t, y)))
      (B := fun t y => BC σ ρ F Φ (cshear σ hσc (t, y)))
      (By := fun t y => ByC σ ρ F Φ (cshear σ hσc (t, y))) hA hB
      (cA.comp (cshear σ hσc).continuous) (sA.comp_isClosedEmbedding emb)
      (cAt.comp (cshear σ hσc).continuous) (sAt.comp_isClosedEmbedding emb)
      (cB.comp (cshear σ hσc).continuous) (sB.comp_isClosedEmbedding emb)
      (cBy.comp (cshear σ hσc).continuous) (sBy.comp_isClosedEmbedding emb)

/-- Away from the shock, a classical solution of `ρ_t + F_x = 0` turns the weak integrand into a
divergence in sheared coordinates. -/
private lemma integrand_eq_div_curved (σ : ℝ → ℝ) (ρ F φ : ℝ → ℝ → ℝ)
    (hρ : ContDiff ℝ 1 (uncurry ρ)) (hF : ContDiff ℝ 1 (uncurry F))
    (hφ : ContDiff ℝ 1 (uncurry φ)) (t x : ℝ)
    (hpde : deriv (fun τ => ρ τ x) t + deriv (F t) x = 0) :
    ρ t x * deriv (fun τ => φ τ x) t + F t x * deriv (φ t) x =
      AtC σ (uncurry ρ) (uncurry φ) (t, x) +
        ByC σ (uncurry ρ) (uncurry F) (uncurry φ) (t, x) := by
  have hρd : Differentiable ℝ (uncurry ρ) := hρ.differentiable one_ne_zero
  have hFd : Differentiable ℝ (uncurry F) := hF.differentiable one_ne_zero
  have hφd : Differentiable ℝ (uncurry φ) := hφ.differentiable one_ne_zero
  rw [deriv_fst_eq hρd, deriv_snd_eq hFd] at hpde
  rw [deriv_fst_eq hφd, deriv_snd_eq hφd]
  simp only [AtC, ByC, uncurry_apply_pair]
  linear_combination (-(φ t x)) * hpde

/-- **Weak residual across a curved shock** (FL-09.5). If `(ρL, FL)` and `(ρR, FR)` are `C¹`
classical solutions of `ρ_t + F_x = 0` left and right of the `C¹` curve `x = σ(t)`, the weak
residual of the glued profile against a `C¹` compactly supported `φ` is
`∫ φ(t, σ t) (σ'(t) [ρ] − [F]) dt`. -/
theorem balance_weak_residual (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) (ρL FL ρR FR : ℝ → ℝ → ℝ)
    (hρL : ContDiff ℝ 1 (uncurry ρL)) (hFL : ContDiff ℝ 1 (uncurry FL))
    (hρR : ContDiff ℝ 1 (uncurry ρR)) (hFR : ContDiff ℝ 1 (uncurry FR))
    (hL : ∀ t x, x < σ t → deriv (fun τ => ρL τ x) t + deriv (FL t) x = 0)
    (hR : ∀ t x, σ t < x → deriv (fun τ => ρR τ x) t + deriv (FR t) x = 0)
    (φ : ℝ → ℝ → ℝ) (hφ : ContDiff ℝ 1 (uncurry φ)) (hφs : HasCompactSupport (uncurry φ)) :
    ∫ t, ∫ x, (curvedProfile σ ρL ρR t x * deriv (fun τ => φ τ x) t +
        curvedProfile σ FL FR t x * deriv (φ t) x) =
      ∫ t, φ t (σ t) * (deriv σ t * (ρR t (σ t) - ρL t (σ t)) - (FR t (σ t) - FL t (σ t))) := by
  have hσc : Continuous σ := hσ.continuous
  obtain ⟨cL, sL, cBL, sBL, intL, -⟩ :=
    side_facts_curved σ hσ hσc (uncurry ρL) (uncurry FL) (uncurry φ) hρL hFL hφ hφs
  obtain ⟨cR, sR, cBR, sBR, -, intR⟩ :=
    side_facts_curved σ hσ hσc (uncurry ρR) (uncurry FR) (uncurry φ) hρR hFR hφ hφs
  have emb := (cshear σ hσc).isClosedEmbedding
  set G : ℝ → ℝ → ℝ := fun t x => curvedProfile σ ρL ρR t x * deriv (fun τ => φ τ x) t +
    curvedProfile σ FL FR t x * deriv (φ t) x with hG
  set DL := AtC σ (uncurry ρL) (uncurry φ) + ByC σ (uncurry ρL) (uncurry FL) (uncurry φ) with hDL
  set DR := AtC σ (uncurry ρR) (uncurry φ) + ByC σ (uncurry ρR) (uncurry FR) (uncurry φ) with hDR
  have inner : ∀ t, ∫ x, G t x =
      (∫ y in Iio 0, DL (cshear σ hσc (t, y))) + ∫ y in Ioi 0, DR (cshear σ hσc (t, y)) := by
    intro t
    rw [← integral_add_right_eq_self (fun x => G t x) (σ t)]
    have hLeq : EqOn (fun y => G t (y + σ t)) (fun y => DL (cshear σ hσc (t, y))) (Iio 0) := by
      intro y hy
      have hlt : y + σ t < σ t := by simpa using (hy : y < 0)
      simp only [hG, curvedProfile, hlt, ↓reduceIte, hDL, Pi.add_apply, cshear_apply]
      exact integrand_eq_div_curved σ ρL FL φ hρL hFL hφ t _ (hL t _ hlt)
    have hReq : EqOn (fun y => G t (y + σ t)) (fun y => DR (cshear σ hσc (t, y))) (Ioi 0) := by
      intro y hy
      have hgt : σ t < y + σ t := by simpa using (hy : 0 < y)
      simp only [hG, curvedProfile, not_lt.2 hgt.le, ↓reduceIte, hDR, Pi.add_apply, cshear_apply]
      exact integrand_eq_div_curved σ ρR FR φ hρR hFR hφ t _ (hR t _ hgt)
    have iL : IntegrableOn (fun y => G t (y + σ t)) (Iio 0) :=
      (integrable_section_snd (cL.comp (cshear σ hσc).continuous) (sL.comp_isClosedEmbedding emb)
        t).integrableOn.congr_fun hLeq.symm measurableSet_Iio
    have iR : IntegrableOn (fun y => G t (y + σ t)) (Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2
        ((integrable_section_snd (cR.comp (cshear σ hσc).continuous)
          (sR.comp_isClosedEmbedding emb) t).integrableOn.congr_fun hReq.symm measurableSet_Ioi)
    have hint : Integrable (fun y => G t (y + σ t)) := by
      rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
      exact iL.union iR
    rw [← integral_add_compl measurableSet_Iio hint, compl_Iio, integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Iio hLeq, setIntegral_congr_fun measurableSet_Ioi hReq]
  rw [integral_congr_ae (ae_of_all _ inner)]
  rw [integral_add (f := fun t => ∫ y in Iio 0, DL (cshear σ hσc (t, y)))
      (g := fun t => ∫ y in Ioi 0, DR (cshear σ hσc (t, y)))
      (integrable_prod_restrict (cL.comp (cshear σ hσc).continuous)
        (sL.comp_isClosedEmbedding emb) _).integral_prod_left
      (integrable_prod_restrict (cR.comp (cshear σ hσc).continuous)
        (sR.comp_isClosedEmbedding emb) _).integral_prod_left]
  simp only [hDL, hDR, Pi.add_apply]
  rw [intL, intR, ← sub_eq_add_neg,
    ← integral_sub (f := fun t => BC σ (uncurry ρL) (uncurry FL) (uncurry φ) (cshear σ hσc (t, 0)))
      (g := fun t => BC σ (uncurry ρR) (uncurry FR) (uncurry φ) (cshear σ hσc (t, 0)))
      (integrable_section_fst (cBL.comp (cshear σ hσc).continuous)
        (sBL.comp_isClosedEmbedding emb) 0)
      (integrable_section_fst (cBR.comp (cshear σ hσc).continuous)
        (sBR.comp_isClosedEmbedding emb) 0)]
  congr 1
  funext t
  simp only [BC, cshear_apply, zero_add, uncurry_apply_pair]
  ring

/-- **Rankine–Hugoniot condition for a balance law across a curved shock** (FL-09.6). The profile
glued along the `C¹` curve `x = σ(t)` from `C¹` classical solutions of `ρ_t + F_x = 0` is a weak
solution iff `σ'(t) (ρR − ρL) = FR − FL` at every point `(t, σ t)` of the shock. -/
theorem balance_rankine_hugoniot (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ) (ρL FL ρR FR : ℝ → ℝ → ℝ)
    (hρL : ContDiff ℝ 1 (uncurry ρL)) (hFL : ContDiff ℝ 1 (uncurry FL))
    (hρR : ContDiff ℝ 1 (uncurry ρR)) (hFR : ContDiff ℝ 1 (uncurry FR))
    (hL : ∀ t x, x < σ t → deriv (fun τ => ρL τ x) t + deriv (FL t) x = 0)
    (hR : ∀ t x, σ t < x → deriv (fun τ => ρR τ x) t + deriv (FR t) x = 0) :
    (∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
      ∫ t, ∫ x, (curvedProfile σ ρL ρR t x * deriv (fun τ => φ τ x) t +
        curvedProfile σ FL FR t x * deriv (φ t) x) = 0) ↔
      ∀ t, deriv σ t * (ρR t (σ t) - ρL t (σ t)) = FR t (σ t) - FL t (σ t) := by
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  constructor
  · intro hweak t₀
    set J : ℝ → ℝ := fun t => deriv σ t * (ρR t (σ t) - ρL t (σ t)) -
      (FR t (σ t) - FL t (σ t)) with hJ
    have hline : Continuous fun t : ℝ => (t, σ t) := continuous_id.prodMk hσ.continuous
    have hJc : Continuous J :=
      ((hσ.continuous_deriv le_rfl).mul
        ((hρR.continuous.comp hline).sub (hρL.continuous.comp hline))).sub
        ((hFR.continuous.comp hline).sub (hFL.continuous.comp hline))
    let χ : ContDiffBump (σ t₀) := ⟨1, 2, by norm_num, by norm_num⟩
    set K : ℝ → ℝ := fun t => χ (σ t) * J t with hK
    have hKc : Continuous K := (χ.continuous.comp hσ.continuous).mul hJc
    have key : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ t, ψ t • K t = 0 := by
      intro ψ hψ hψs
      let φ : ℝ → ℝ → ℝ := fun t x => ψ t * χ x
      have hφ : ContDiff ℝ ∞ (uncurry φ) := by
        show ContDiff ℝ ∞ (fun p : ℝ × ℝ => ψ p.1 * χ p.2)
        exact (hψ.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
      have hφs : HasCompactSupport (uncurry φ) := by
        refine HasCompactSupport.intro (hψs.isCompact.prod χ.hasCompactSupport.isCompact) ?_
        intro p hp
        by_contra hne
        apply hp
        have hne' : ψ p.1 * χ p.2 ≠ 0 := hne
        exact ⟨subset_tsupport _ (left_ne_zero_of_mul hne'),
          subset_tsupport _ (right_ne_zero_of_mul hne')⟩
      have hw := hweak φ hφ hφs
      rw [balance_weak_residual σ hσ ρL FL ρR FR hρL hFL hρR hFR hL hR φ (hφ.of_le h1) hφs] at hw
      have e : (fun t => ψ t • K t) = fun t => φ t (σ t) *
          (deriv σ t * (ρR t (σ t) - ρL t (σ t)) - (FR t (σ t) - FL t (σ t))) := by
        funext t
        simp only [φ, hK, hJ, smul_eq_mul]
        ring
      rw [e]
      exact hw
    have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hKc.locallyIntegrable key
    have hK0 : K = fun _ => 0 := (hKc.ae_eq_iff_eq volume continuous_const).1 hae
    have hχ0 : χ (σ t₀) = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
    have h0 := congrFun hK0 t₀
    simp only [hK, hχ0, one_mul, hJ] at h0
    linarith
  · intro hRH φ hφ hφs
    rw [balance_weak_residual σ hσ ρL FL ρR FR hρL hFL hρR hFR hL hR φ (hφ.of_le h1) hφs]
    simp [hRH]

/-- **Rankine–Hugoniot condition for a scalar conservation law across a curved shock**
(FL-09.7). A profile made of `C¹` classical solutions `uL` left and `uR` right of the `C¹` curve
`x = σ(t)` is a weak solution of `u_t + f(u)_x = 0` iff `σ'(t) (u⁺ − u⁻) = f(u⁺) − f(u⁻)` at every
point `(t, σ t)` of the shock. -/
theorem rankine_hugoniot_curved (f : ℝ → ℝ) (σ : ℝ → ℝ) (uL uR : ℝ → ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hσ : ContDiff ℝ 1 σ)
    (huL : ContDiff ℝ 1 (uncurry uL)) (huR : ContDiff ℝ 1 (uncurry uR))
    (hL : ∀ t x, x < σ t → deriv (fun τ => uL τ x) t + deriv (fun y => f (uL t y)) x = 0)
    (hR : ∀ t x, σ t < x → deriv (fun τ => uR τ x) t + deriv (fun y => f (uR t y)) x = 0) :
    IsWeakSolution f (curvedProfile σ uL uR) ↔
      ∀ t, deriv σ t * (uR t (σ t) - uL t (σ t)) = f (uR t (σ t)) - f (uL t (σ t)) := by
  have hfc : ∀ t x, f (curvedProfile σ uL uR t x) =
      curvedProfile σ (fun t x => f (uL t x)) (fun t x => f (uR t x)) t x := by
    intro t x
    unfold curvedProfile
    split_ifs <;> rfl
  have e := balance_rankine_hugoniot σ hσ uL (fun t x => f (uL t x)) uR (fun t x => f (uR t x))
    huL (hf.comp huL) huR (hf.comp huR) hL hR
  unfold IsWeakSolution
  simp only [hfc]
  exact e

/-- **Rankine–Hugoniot conditions for a system of conservation laws** (FL-09.8). For
`u_t + f(u)_x = 0` with `u ∈ ℝⁿ`, a profile glued along the `C¹` curve `x = σ(t)` from `C¹`
classical solutions with `C¹` flux fields is a weak solution iff
`σ'(t) (u⁺ − u⁻) = f(u⁺) − f(u⁻)` componentwise at every point of the shock. -/
theorem rankine_hugoniot_system {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (σ : ℝ → ℝ)
    (hσ : ContDiff ℝ 1 σ) (uL uR : ℝ → ℝ → Fin n → ℝ)
    (huL : ∀ i, ContDiff ℝ 1 (uncurry fun t x => uL t x i))
    (huR : ∀ i, ContDiff ℝ 1 (uncurry fun t x => uR t x i))
    (hfL : ∀ i, ContDiff ℝ 1 (uncurry fun t x => f (uL t x) i))
    (hfR : ∀ i, ContDiff ℝ 1 (uncurry fun t x => f (uR t x) i))
    (hL : ∀ i t x, x < σ t →
      deriv (fun τ => uL τ x i) t + deriv (fun y => f (uL t y) i) x = 0)
    (hR : ∀ i t x, σ t < x →
      deriv (fun τ => uR τ x i) t + deriv (fun y => f (uR t y) i) x = 0) :
    IsWeakSolutionSystem f (curvedProfile σ uL uR) ↔
      ∀ t i, deriv σ t * (uR t (σ t) i - uL t (σ t) i) =
        f (uR t (σ t)) i - f (uL t (σ t)) i := by
  have hu : ∀ i t x, curvedProfile σ uL uR t x i =
      curvedProfile σ (fun t x => uL t x i) (fun t x => uR t x i) t x := by
    intro i t x
    unfold curvedProfile
    split_ifs <;> rfl
  have hf : ∀ i t x, f (curvedProfile σ uL uR t x) i =
      curvedProfile σ (fun t x => f (uL t x) i) (fun t x => f (uR t x) i) t x := by
    intro i t x
    unfold curvedProfile
    split_ifs <;> rfl
  unfold IsWeakSolutionSystem
  simp only [hu, hf]
  constructor
  · intro h t i
    exact (balance_rankine_hugoniot σ hσ (fun t x => uL t x i)
      (fun t x => f (uL t x) i) (fun t x => uR t x i) (fun t x => f (uR t x) i)
      (huL i) (hfL i) (huR i) (hfR i) (hL i) (hR i)).1 (h i) t
  · intro h i
    exact (balance_rankine_hugoniot σ hσ (fun t x => uL t x i)
      (fun t x => f (uL t x) i) (fun t x => uR t x i) (fun t x => f (uR t x) i)
      (huL i) (hfL i) (huR i) (hfR i) (hL i) (hR i)).2 (fun t => h t i)

/-- The shock-frame balances from the three Euler jump conditions, in primitive variables. -/
private lemma euler_primitive_balances (γ s ρa ρb wa wb pa pb : ℝ) (hγ : 1 < γ)
    (hρa : 0 < ρa) (hρb : 0 < ρb)
    (h0 : s * (ρb - ρa) = ρb * wb - ρa * wa)
    (h1 : s * (ρb * wb - ρa * wa) = (ρb * wb ^ 2 + pb) - (ρa * wa ^ 2 + pa))
    (h2 : s * ((pb / (γ - 1) + ρb * wb ^ 2 / 2) - (pa / (γ - 1) + ρa * wa ^ 2 / 2)) =
      (pb / (γ - 1) + ρb * wb ^ 2 / 2 + pb) * wb - (pa / (γ - 1) + ρa * wa ^ 2 / 2 + pa) * wa)
    (hM : ρa * (wa - s) ≠ 0) :
    Stoodfast.Physics.Continuum.RankineHugoniot γ (ρa * (wa - s)) pa (1 / ρa) (wa - s)
      pb (1 / ρb) (wb - s) := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have ha0 : ρa ≠ 0 := hρa.ne'
  have hb0 : ρb ≠ 0 := hρb.ne'
  have hMb : ρb * (wb - s) = ρa * (wa - s) := by linear_combination -h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_comm ρa, mul_assoc, mul_one_div_cancel ha0, mul_one]
  · rw [← hMb, mul_comm ρb, mul_assoc, mul_one_div_cancel hb0, mul_one]
  · have ka : (ρa * (wa - s)) ^ 2 * (1 / ρa) = ρa * (wa - s) ^ 2 := by
      field_simp
    have kb : (ρa * (wa - s)) ^ 2 * (1 / ρb) = ρb * (wb - s) ^ 2 := by
      rw [← hMb]; field_simp
    rw [ka, kb]
    linear_combination h1 - s * h0
  · have hg : γ / (γ - 1) = 1 / (γ - 1) + 1 := by field_simp; ring
    have key : pa * (wa - s) * (1 / (γ - 1) + 1) + ρa * (wa - s) ^ 3 / 2 =
        pb * (wb - s) * (1 / (γ - 1) + 1) + ρb * (wb - s) ^ 3 / 2 := by
      linear_combination h2 - s * h1 + s ^ 2 / 2 * h0
    apply mul_left_cancel₀ hM
    rw [hg]
    calc ρa * (wa - s) * ((1 / (γ - 1) + 1) * pa * (1 / ρa) + (wa - s) ^ 2 / 2)
        = pa * (wa - s) * (1 / (γ - 1) + 1) + ρa * (wa - s) ^ 3 / 2 := by
          field_simp
      _ = pb * (wb - s) * (1 / (γ - 1) + 1) + ρb * (wb - s) ^ 3 / 2 := key
      _ = ρa * (wa - s) * ((1 / (γ - 1) + 1) * pb * (1 / ρb) + (wb - s) ^ 2 / 2) := by
          rw [← hMb]; field_simp

/-- The Euler jump conditions in conserved variables give the shock-frame balances. -/
private lemma euler_jump_balances (γ s : ℝ) (a b : Fin 3 → ℝ) (hγ : 1 < γ) (ha : 0 < a 0)
    (hb : 0 < b 0) (hJ : ∀ i, s * (b i - a i) = eulerFlux γ b i - eulerFlux γ a i)
    (hm : a 1 - s * a 0 ≠ 0) :
    Stoodfast.Physics.Continuum.RankineHugoniot γ (a 1 - s * a 0) (eulerPressure γ a)
      (1 / a 0) (a 1 / a 0 - s) (eulerPressure γ b) (1 / b 0) (b 1 / b 0 - s) := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have ha0 : a 0 ≠ 0 := ha.ne'
  have hb0 : b 0 ≠ 0 := hb.ne'
  have hmeq : a 1 - s * a 0 = a 0 * (a 1 / a 0 - s) := by field_simp
  have ha1 : a 1 = a 0 * (a 1 / a 0) := by field_simp
  have hb1 : b 1 = b 0 * (b 1 / b 0) := by field_simp
  have haE : a 2 = eulerPressure γ a / (γ - 1) + a 0 * (a 1 / a 0) ^ 2 / 2 := by
    unfold eulerPressure; field_simp; ring
  have hbE : b 2 = eulerPressure γ b / (γ - 1) + b 0 * (b 1 / b 0) ^ 2 / 2 := by
    unfold eulerPressure; field_simp; ring
  have f0 : ∀ q, eulerFlux γ q 0 = q 1 := fun q => rfl
  have f1 : ∀ q, eulerFlux γ q 1 = q 1 ^ 2 / q 0 + eulerPressure γ q := fun q => rfl
  have f2 : ∀ q, eulerFlux γ q 2 = (q 2 + eulerPressure γ q) * q 1 / q 0 := fun q => rfl
  have j0 := hJ 0
  have j1 := hJ 1
  have j2 := hJ 2
  rw [f0, f0] at j0
  rw [f1, f1] at j1
  rw [f2, f2] at j2
  rw [hmeq]
  refine euler_primitive_balances γ s (a 0) (b 0) (a 1 / a 0) (b 1 / b 0) (eulerPressure γ a)
    (eulerPressure γ b) hγ ha hb ?_ ?_ ?_ ?_
  · rw [← ha1, ← hb1]; exact j0
  · rw [← ha1, ← hb1, j1]; field_simp
  · rw [← haE, ← hbE, j2]; ring
  · rw [← hmeq]; exact hm

/-- **Gas-dynamics Rankine–Hugoniot relations from the Euler equations** (FL-09.9). If the
profile glued along the `C¹` curve `x = σ(t)` from `C¹` classical solutions `qL`, `qR` of the
one-dimensional Euler equations of a perfect gas (`γ > 1`, conserved variables `(ρ, ρw, E)`, `C¹`
flux fields) is a weak solution, then at every time with positive densities on the shock and
nonzero mass flux `m = ρ⁻ (w⁻ − σ')` the shock-frame states satisfy the mass, momentum and energy
balances `u = m v`, `p₁ + m² v₁ = p₂ + m² v₂`, `γ/(γ − 1) p₁ v₁ + u₁²/2 = γ/(γ − 1) p₂ v₂ + u₂²/2`
with `v = 1/ρ` and `u = w − σ'`. -/
theorem euler_shock_rankine_hugoniot (γ : ℝ) (hγ : 1 < γ) (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ)
    (qL qR : ℝ → ℝ → Fin 3 → ℝ)
    (hqL : ∀ i, ContDiff ℝ 1 (uncurry fun t x => qL t x i))
    (hqR : ∀ i, ContDiff ℝ 1 (uncurry fun t x => qR t x i))
    (hfL : ∀ i, ContDiff ℝ 1 (uncurry fun t x => eulerFlux γ (qL t x) i))
    (hfR : ∀ i, ContDiff ℝ 1 (uncurry fun t x => eulerFlux γ (qR t x) i))
    (hL : ∀ i t x, x < σ t →
      deriv (fun τ => qL τ x i) t + deriv (fun y => eulerFlux γ (qL t y) i) x = 0)
    (hR : ∀ i t x, σ t < x →
      deriv (fun τ => qR τ x i) t + deriv (fun y => eulerFlux γ (qR t y) i) x = 0)
    (hweak : IsWeakSolutionSystem (eulerFlux γ) (curvedProfile σ qL qR)) (t : ℝ)
    (hρL : 0 < qL t (σ t) 0) (hρR : 0 < qR t (σ t) 0)
    (hm : qL t (σ t) 1 - deriv σ t * qL t (σ t) 0 ≠ 0) :
    Stoodfast.Physics.Continuum.RankineHugoniot γ (qL t (σ t) 1 - deriv σ t * qL t (σ t) 0)
      (eulerPressure γ (qL t (σ t))) (1 / qL t (σ t) 0) (qL t (σ t) 1 / qL t (σ t) 0 - deriv σ t)
      (eulerPressure γ (qR t (σ t))) (1 / qR t (σ t) 0)
      (qR t (σ t) 1 / qR t (σ t) 0 - deriv σ t) := by
  have hJ := (rankine_hugoniot_system (eulerFlux γ) σ hσ qL qR hqL hqR hfL hfR hL hR).1 hweak t
  exact euler_jump_balances γ (deriv σ t) (qL t (σ t)) (qR t (σ t)) hγ hρL hρR hJ hm

/-- **Normal-shock pressure ratio from the Euler equations** (FL-09.10). Under the hypotheses of
FL-09.9, with positive upstream pressure and a density jump, the pressure ratio across the shock
is `p₂/p₁ = 1 + 2γ/(γ + 1)(M₁² − 1)`, `M₁ = u₁/√(γ p₁ v₁)` the shock-frame upstream Mach number. -/
theorem euler_shock_pressure_ratio (γ : ℝ) (hγ : 1 < γ) (σ : ℝ → ℝ) (hσ : ContDiff ℝ 1 σ)
    (qL qR : ℝ → ℝ → Fin 3 → ℝ)
    (hqL : ∀ i, ContDiff ℝ 1 (uncurry fun t x => qL t x i))
    (hqR : ∀ i, ContDiff ℝ 1 (uncurry fun t x => qR t x i))
    (hfL : ∀ i, ContDiff ℝ 1 (uncurry fun t x => eulerFlux γ (qL t x) i))
    (hfR : ∀ i, ContDiff ℝ 1 (uncurry fun t x => eulerFlux γ (qR t x) i))
    (hL : ∀ i t x, x < σ t →
      deriv (fun τ => qL τ x i) t + deriv (fun y => eulerFlux γ (qL t y) i) x = 0)
    (hR : ∀ i t x, σ t < x →
      deriv (fun τ => qR τ x i) t + deriv (fun y => eulerFlux γ (qR t y) i) x = 0)
    (hweak : IsWeakSolutionSystem (eulerFlux γ) (curvedProfile σ qL qR)) (t : ℝ)
    (hρL : 0 < qL t (σ t) 0) (hρR : 0 < qR t (σ t) 0)
    (hm : qL t (σ t) 1 - deriv σ t * qL t (σ t) 0 ≠ 0)
    (hp : 0 < eulerPressure γ (qL t (σ t))) (hjump : qR t (σ t) 0 ≠ qL t (σ t) 0) :
    eulerPressure γ (qR t (σ t)) / eulerPressure γ (qL t (σ t)) =
      Stoodfast.Fields.Fluids.Compressible.normalShockRatio
        ((qL t (σ t) 1 / qL t (σ t) 0 - deriv σ t) /
          Real.sqrt (γ * eulerPressure γ (qL t (σ t)) * (1 / qL t (σ t) 0))) γ := by
  have hv : 1 / qR t (σ t) 0 ≠ 1 / qL t (σ t) 0 := by
    intro h
    exact hjump (by simpa using h)
  exact Stoodfast.Fields.Fluids.Compressible.normalShock_derived hγ hp (by positivity)
    (euler_shock_rankine_hugoniot γ hγ σ hσ qL qR hqL hqR hfL hfR hL hR hweak t hρL hρR hm) hv

end Coelestis.ContinuumMechanics
