import Mathlib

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

/-- The Burgers flux `f(u) = u²/2`. -/
noncomputable def burgers (u : ℝ) : ℝ := u ^ 2 / 2

theorem burgers_contDiff : ContDiff ℝ 1 burgers := by
  unfold burgers; fun_prop

/-- The constant state `c` on the whole plane. -/
def const2 (c : ℝ) : ℝ → ℝ → ℝ := fun _ _ => c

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
