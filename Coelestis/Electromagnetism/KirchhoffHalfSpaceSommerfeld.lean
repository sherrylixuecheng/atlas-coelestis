import Mathlib
import Coelestis.Electromagnetism.KirchhoffScreenFresnel

/-!
# EL-10 · The five far faces of the Kirchhoff box vanish under the Sommerfeld condition

Scalar, monochromatic diffraction in `ℝ³` (`EuclideanSpace ℝ (Fin 3)`), real wavenumber `k`.
The screen is the plane `x₂ = c`; the diffracted field `u` lives in the half-space `x₂ ≥ c`.
EL-63 (`kirchhoff_box_screen_representation`) writes `u(x₀)` as the Kirchhoff screen integral
over the bottom face of a box plus the explicit contribution `kirchhoffScreenRemainder` of the
five other faces. This module takes the boxes `[-L, L] × [-L, L] × [c, L]`
(`halfSpaceBoxLower c L`, `halfSpaceBoxUpper L`) and shows that the five-face contribution tends
to `0` as `L → ∞`, so that `u(x₀)` is the limit of the screen integrals over the growing
rectangles `[-L, L]²`: Kirchhoff's integral for the half-space.

Setting and assumptions (all explicit hypotheses).
* `hDecay`: `|u(x)| ≤ M/|x|` for `|x| ≥ R₀` in the half-space.
* `hSommerfeld`: the Sommerfeld radiation condition in gradient (componentwise) form,
  `|∂ᵢu(x) - ik (xᵢ/|x|) u(x)| = o(1/|x|)` uniformly in the half-space.
  The gradient form is needed because the far faces of a box are not orthogonal to the radial
  direction; the purely radial condition `∂ᵣu - iku = o(1/r)` does not control `∂ₙu` on a box
  face pointwise.
* For the representation itself (as in EL-63): `u` is `C²` on `ℝ³` and solves `Δu + k²u = 0` at
  every point of the half-space.

Proof sketch. With `y = x - x₀`, `ρ = |y|`, `G = e^{ikρ}/(4πρ)` and
`∂ᵢG = (ik - 1/ρ) G yᵢ/ρ` (`kirchhoffPartial3_green_shift`),
`G∂ᵢu - u∂ᵢG = G(∂ᵢu - ik x̂ᵢ u) + ik G u (x̂ᵢ - ŷᵢ) + u G ŷᵢ/ρ`. For `|x| ≥ 2|x₀|` one has
`ρ ≥ |x|/2`, `|x̂ᵢ - ŷᵢ| ≤ 2|x₀|/|x|`, so the integrand is at most
`(ε + M(2|k||x₀| + 2)/|x|)/(2π|x|²)` (`norm_kirchhoffGreenFlux3_le_of_sommerfeld`). Every point
of the five far faces has `|x| ≥ L`, and each face has area at most `4L²`, so each face
contributes at most `2(ε + M(2|k||x₀|+2)/L)/π`. Neither integrability nor regularity is needed
for this bound.

Not covered: the derivation of the gradient form and of the `O(1/r)` bound from the radial
Sommerfeld condition alone (Wilcox–Atkinson expansion or a Rellich/power-balance argument as in
EL-45); integrability of the traces on the whole screen plane (the limit is taken along growing
rectangles, not as an improper integral); oblique incidence; Rayleigh–Sommerfeld forms.

Catalogue: EL-10 (draft toward the half-space Kirchhoff integral). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Real Set
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Lower corner `(-L, -L, c)` of the half-space box above the screen `x₂ = c`. -/
def halfSpaceBoxLower (c L : ℝ) : Fin 3 → ℝ := ![-L, -L, c]

/-- Upper corner `(L, L, L)` of the half-space box. -/
def halfSpaceBoxUpper (L : ℝ) : Fin 3 → ℝ := ![L, L, L]

/-- Coordinate derivative of the translated outgoing Green function:
`∂ᵢG(x - p) = (ik - 1/ρ) G(x - p) (x - p)ᵢ/ρ` with `ρ = |x - p|`. -/
theorem kirchhoffPartial3_green_shift (k : ℝ) (p x : E3) (hx : x ≠ p) (i : Fin 3) :
    kirchhoffPartial3 (fun y => kirchhoffGreen3 k (y - p)) i x =
      ((k : ℂ) * Complex.I - 1 / ((‖x - p‖ : ℝ) : ℂ)) * kirchhoffGreen3 k (x - p) *
        (((x - p) i / ‖x - p‖ : ℝ) : ℂ) := by
  set e : E3 := EuclideanSpace.single i (1 : ℝ) with he
  have hne : x - p ≠ 0 := sub_ne_zero.mpr hx
  have hρ : 0 < ‖x - p‖ := norm_pos_iff.mpr hne
  have h1 : DifferentiableAt ℝ (kirchhoffGreen3 k) (x - p) :=
    (contDiffAt_kirchhoffGreen3 k hne).differentiableAt (by norm_num)
  have hdiff : DifferentiableAt ℝ (fun y => kirchhoffGreen3 k (y - p)) x :=
    DifferentiableAt.comp (g := kirchhoffGreen3 k) (f := fun y => y - p) x h1
      (differentiableAt_id.sub_const _)
  have hl : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hline := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hf : HasDerivAt (fun t : ℝ => x + t • e - p) e 0 := hl.sub_const p
  have hsq := hf.norm_sq
  have hval : x + (0 : ℝ) • e - p = x - p := by simp
  rw [hval] at hsq
  have hsq0 : ‖x + (0 : ℝ) • e - p‖ ^ 2 ≠ 0 := by rw [hval]; positivity
  have hn : HasDerivAt (fun t : ℝ => ‖x + t • e - p‖) ((x - p) i / ‖x - p‖) 0 := by
    have h2 := hsq.sqrt hsq0
    have hfun : (fun t : ℝ => Real.sqrt (‖x + t • e - p‖ ^ 2)) = fun t => ‖x + t • e - p‖ := by
      funext t; exact Real.sqrt_sq (norm_nonneg _)
    rw [hfun, Real.sqrt_sq (norm_nonneg _)] at h2
    convert h2 using 1
    have hin : inner ℝ (x - p) e = (x - p) i := by
      rw [he, EuclideanSpace.inner_single_right]; simp
    rw [hin, hval]
    field_simp
  have hnC := hn.ofReal_comp
  have hnum := (hnC.const_mul (Complex.I * k)).cexp
  have hden := hnC.const_mul (4 * (π : ℂ))
  have hρC : ((‖x - p‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hval' : x + (0 : ℝ) • e - p = x - p := hval
  have hden0 : 4 * (π : ℂ) * ((‖x + (0 : ℝ) • e - p‖ : ℝ) : ℂ) ≠ 0 := by
    rw [hval']; exact mul_ne_zero (mul_ne_zero (by norm_num) hπ) hρC
  have hq := hnum.div hden hden0
  have hfs : ((fun y => kirchhoffGreen3 k (y - p)) ∘ fun t : ℝ => x + t • e) =
      fun t : ℝ => Complex.exp (Complex.I * k * ((‖x + t • e - p‖ : ℝ) : ℂ)) /
        (4 * π * ((‖x + t • e - p‖ : ℝ) : ℂ)) := by
    funext t
    simp only [Function.comp_apply, kirchhoffGreen3]
  rw [hfs] at hline
  have huniq := hline.unique hq
  rw [kirchhoffPartial3, ← he, huniq, hval', kirchhoffGreen3]
  push_cast
  field_simp

/-- Coordinates of a unit-vector difference: `|xᵢ/|x| - yᵢ/|y|| ≤ 2|x - y|/|x|`. -/
theorem abs_unit_coord_sub_le (x y : E3) (i : Fin 3) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    |x i / ‖x‖ - y i / ‖y‖| ≤ 2 * ‖x - y‖ / ‖x‖ := by
  have hsplit : x i / ‖x‖ - y i / ‖y‖ =
      (x i - y i) / ‖x‖ + y i * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
    field_simp; ring
  have h1 : |x i - y i| ≤ ‖x - y‖ := by
    have := PiLp.norm_apply_le (x - y) i
    simpa [Real.norm_eq_abs] using this
  have h2 : |y i| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have h3 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
    rw [norm_sub_rev x y]; exact abs_norm_sub_norm_le y x
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_of_pos hx, abs_of_pos (mul_pos hx hy)]
  have hA : |x i - y i| / ‖x‖ ≤ ‖x - y‖ / ‖x‖ := div_le_div_of_nonneg_right h1 hx.le
  have hB : |y i| * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) ≤ ‖x - y‖ / ‖x‖ := by
    rw [div_le_div_iff₀ (mul_pos hx hy) hx]
    have : |y i| * |‖y‖ - ‖x‖| ≤ ‖y‖ * ‖x - y‖ :=
      mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (x - y)]
  have h2x : 2 * ‖x - y‖ / ‖x‖ = ‖x - y‖ / ‖x‖ + ‖x - y‖ / ‖x‖ := by ring
  linarith

/-- The norm of the outgoing Green function: `|G(y)| = 1/(4π|y|)`. -/
theorem norm_kirchhoffGreen3 (k : ℝ) (y : E3) : ‖kirchhoffGreen3 k y‖ = 1 / (4 * π * ‖y‖) := by
  rw [kirchhoffGreen3, norm_div, norm_mul, norm_mul]
  have hexp : ‖Complex.exp (Complex.I * k * ((‖y‖ : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hexp]
  simp [abs_of_pos Real.pi_pos]

/-- **Pointwise bound on the Kirchhoff integrand far from the source point.** If
`|x| ≥ 2|p|`, `|u(x)| ≤ M/|x|` and `|∂ᵢu(x) - ik (xᵢ/|x|) u(x)| ≤ ε/|x|`, then
`|G(x-p)∂ᵢu(x) - u(x)∂ᵢG(x-p)| ≤ (ε + M(2|k||p| + 2)/|x|)/(2π|x|²)`. -/
theorem norm_kirchhoffGreenFlux3_le_of_sommerfeld (k : ℝ) (u : E3 → ℂ) (p x : E3) (i : Fin 3)
    {M ε : ℝ} (hx : 0 < ‖x‖) (hp : 2 * ‖p‖ ≤ ‖x‖) (hu : ‖u x‖ ≤ M / ‖x‖)
    (hgrad : ‖kirchhoffPartial3 u i x - (k : ℂ) * Complex.I * ((x i / ‖x‖ : ℝ) : ℂ) * u x‖ ≤
      ε / ‖x‖) :
    ‖kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - p)) u i x‖ ≤
      (ε + M * (2 * |k| * ‖p‖ + 2) / ‖x‖) / (2 * π * ‖x‖ ^ 2) := by
  set r := ‖x‖ with hr
  set ρ := ‖x - p‖ with hρdef
  have hρlow : r / 2 ≤ ρ := by
    have := norm_sub_norm_le x p
    rw [← hr, ← hρdef] at *
    linarith [abs_norm_sub_norm_le x p, norm_sub_norm_le x p,
      show r - ‖p‖ ≤ ρ from by simpa [hr, hρdef] using norm_sub_norm_le x p]
  have hρ : 0 < ρ := by linarith
  have hxp : x ≠ p := by
    intro h; rw [h, sub_self, norm_zero] at hρdef; linarith
  have hM : 0 ≤ M := by
    have : 0 ≤ M / r := (norm_nonneg _).trans hu
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith [h.2])
  have hε : 0 ≤ ε := by
    have : 0 ≤ ε / r := (norm_nonneg _).trans hgrad
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith [h.2])
  set g := kirchhoffGreen3 k (x - p) with hg
  set d := kirchhoffPartial3 u i x - (k : ℂ) * Complex.I * ((x i / r : ℝ) : ℂ) * u x with hd
  have hgn : ‖g‖ ≤ 1 / (2 * π * r) := by
    rw [hg, norm_kirchhoffGreen3, ← hρdef]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [Real.pi_pos]
  have hflux : kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - p)) u i x =
      g * d + (k : ℂ) * Complex.I * g * u x * (((x i / r - (x - p) i / ρ) : ℝ) : ℂ) +
        u x * g * ((((x - p) i / ρ) / ρ : ℝ) : ℂ) := by
    rw [kirchhoffGreenFlux3, kirchhoffPartial3_green_shift k p x hxp i, ← hg, ← hρdef, hd]
    have hρC : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    push_cast
    field_simp
    ring
  have hunit : |x i / r - (x - p) i / ρ| ≤ 2 * ‖p‖ / r := by
    have := abs_unit_coord_sub_le x (x - p) i hx hρ
    simpa [hr, hρdef] using this
  have hcoord : |(x - p) i| ≤ ρ := by
    simpa [Real.norm_eq_abs, hρdef] using PiLp.norm_apply_le (x - p) i
  have hq : |((x - p) i / ρ) / ρ| ≤ 2 / r := by
    rw [abs_div, abs_div, abs_of_pos hρ, div_div]
    rw [div_le_div_iff₀ (by positivity) hx]
    nlinarith
  rw [hflux]
  have hun0 : 0 ≤ ‖u x‖ := norm_nonneg _
  have hg0 : 0 ≤ ‖g‖ := norm_nonneg _
  have t1 : ‖g * d‖ ≤ 1 / (2 * π * r) * (ε / r) := by
    rw [norm_mul]; exact mul_le_mul hgn hgrad (norm_nonneg _) (by positivity)
  have t2 : ‖(k : ℂ) * Complex.I * g * u x * (((x i / r - (x - p) i / ρ) : ℝ) : ℂ)‖ ≤
      |k| * (1 / (2 * π * r)) * (M / r) * (2 * ‖p‖ / r) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
    gcongr
  have t3 : ‖u x * g * ((((x - p) i / ρ) / ρ : ℝ) : ℂ)‖ ≤
      (M / r) * (1 / (2 * π * r)) * (2 / r) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have hsum : 1 / (2 * π * r) * (ε / r) + |k| * (1 / (2 * π * r)) * (M / r) * (2 * ‖p‖ / r) +
      (M / r) * (1 / (2 * π * r)) * (2 / r) =
      (ε + M * (2 * |k| * ‖p‖ + 2) / r) / (2 * π * r ^ 2) := by
    field_simp
    ring
  calc _ ≤ ‖g * d‖ + ‖(k : ℂ) * Complex.I * g * u x * (((x i / r - (x - p) i / ρ) : ℝ) : ℂ)‖ +
        ‖u x * g * ((((x - p) i / ρ) / ρ : ℝ) : ℂ)‖ := norm_add₃_le
    _ ≤ _ := by rw [← hsum]; linarith

/-- A face integral is bounded by a pointwise bound on the face times the face area. -/
theorem norm_kirchhoffBoxFace_le (k : ℝ) (u : E3 → ℂ) (p : E3) (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (i : Fin 3) (v : ℝ) (hv : v ∈ Icc (a i) (b i)) (C : ℝ)
    (hC : ∀ y : Fin 3 → ℝ, y ∈ Icc a b → y i = v →
      ‖kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - p)) u i (WithLp.toLp 2 y)‖ ≤ C) :
    ‖kirchhoffBoxFace k u p a b i v‖ ≤
      C * ∏ j : Fin 2, (b (i.succAbove j) - a (i.succAbove j)) := by
  have hab' : a ∘ i.succAbove ≤ b ∘ i.succAbove := fun j => hab _
  rw [kirchhoffBoxFace]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Icc (a ∘ i.succAbove) (b ∘ i.succAbove))
    (f := fun w => kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - p)) u i
      (WithLp.toLp 2 (Fin.insertNth i v w))) (C := C) measure_Icc_lt_top (fun w hw =>
        hC _ (Fin.insertNth_mem_Icc.2 ⟨hv, hw⟩) (by simp))
  rw [measureReal_def, volume_Icc_pi_toReal hab'] at h
  simpa using h

/-- Every side of the half-space box `[-L, L]² × [c, L]` lies in `[0, 2L]` when `|c| ≤ L`. -/
theorem halfSpaceBox_side (c L : ℝ) (hcL : |c| ≤ L) (j : Fin 3) :
    0 ≤ halfSpaceBoxUpper L j - halfSpaceBoxLower c L j ∧
      halfSpaceBoxUpper L j - halfSpaceBoxLower c L j ≤ 2 * L := by
  have h1 := neg_abs_le c
  have h2 := le_abs_self c
  fin_cases j <;> simp [halfSpaceBoxUpper, halfSpaceBoxLower] <;> constructor <;> linarith

/-- **The five far faces vanish.** Under the decay bound `|u| ≤ M/|x|` and the gradient
Sommerfeld condition in the half-space `x₂ ≥ c`, the contribution of the five faces other than
the screen face of the box `[-L, L]² × [c, L]` tends to `0` as `L → ∞`, for every observation
point `p`. -/
theorem kirchhoffScreenRemainder_tendsto_zero (k c : ℝ) (u : E3 → ℂ) (p : E3)
    (hDecay : ∃ M R₀ : ℝ, ∀ y : E3, c ≤ y 2 → R₀ ≤ ‖y‖ → ‖u y‖ ≤ M / ‖y‖)
    (hSommerfeld : ∀ ε > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ∀ i : Fin 3,
      ‖kirchhoffPartial3 u i y - (k : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) * u y‖ ≤
        ε / ‖y‖) :
    Tendsto (fun L : ℝ =>
      kirchhoffScreenRemainder k u p (halfSpaceBoxLower c L) (halfSpaceBoxUpper L))
      atTop (𝓝 0) := by
  obtain ⟨M, R₀, hM⟩ := hDecay
  rw [Metric.tendsto_atTop]
  intro η hη
  set K : ℝ := 2 * |k| * ‖p‖ + 2 with hK
  have hK0 : 0 < K := by positivity
  set Mp : ℝ := max M 1 with hMp
  have hMp0 : 0 < Mp := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε : ℝ := η / 20 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨R, hR⟩ := hSommerfeld ε hε
  refine ⟨max (max (max R₀ R) (max (2 * ‖p‖) |c|)) (max 1 (Mp * K / ε)), fun L hL => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨⟨hLR₀, hLR⟩, hLp, hLc⟩, hL1, hLM⟩ := hL
  have hL0 : 0 < L := by linarith
  have hab : halfSpaceBoxLower c L ≤ halfSpaceBoxUpper L := fun j =>
    by linarith [(halfSpaceBox_side c L hLc j).1]
  -- pointwise bound on every far face
  set C : ℝ := (ε + Mp * K / L) / (2 * π * L ^ 2) with hC
  have hpt : ∀ (i : Fin 3) (y : Fin 3 → ℝ), y ∈ Icc (halfSpaceBoxLower c L) (halfSpaceBoxUpper L) →
      |y i| = L →
      ‖kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - p)) u i (WithLp.toLp 2 y)‖ ≤ C := by
    intro i y hy hyi
    set Y : E3 := WithLp.toLp 2 y
    have hYi : |Y i| = L := hyi
    have hnorm : L ≤ ‖Y‖ := by
      have := PiLp.norm_apply_le Y i
      rw [Real.norm_eq_abs, hYi] at this; exact this
    have hY0 : 0 < ‖Y‖ := by linarith
    have hc2 : c ≤ Y 2 := by
      have := hy.1 2
      simpa [halfSpaceBoxLower] using this
    have hu : ‖u Y‖ ≤ Mp / ‖Y‖ :=
      (hM Y hc2 (by linarith)).trans (div_le_div_of_nonneg_right (le_max_left _ _) hY0.le)
    have hb := norm_kirchhoffGreenFlux3_le_of_sommerfeld k u p Y i hY0 (by linarith) hu
      (hR Y hc2 (by linarith) i)
    refine hb.trans ?_
    rw [hC, ← hK]
    have hnum : ε + Mp * K / ‖Y‖ ≤ ε + Mp * K / L := by
      gcongr
    have hden : 2 * π * L ^ 2 ≤ 2 * π * ‖Y‖ ^ 2 := by gcongr
    calc (ε + Mp * K / ‖Y‖) / (2 * π * ‖Y‖ ^ 2) ≤ (ε + Mp * K / L) / (2 * π * ‖Y‖ ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (ε + Mp * K / L) / (2 * π * L ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  -- each face is at most `C · 4L²`
  have hface : ∀ (i : Fin 3) (v : ℝ), v ∈ Icc (halfSpaceBoxLower c L i) (halfSpaceBoxUpper L i) →
      |v| = L →
      ‖kirchhoffBoxFace k u p (halfSpaceBoxLower c L) (halfSpaceBoxUpper L) i v‖ ≤ C * (2 * L) ^ 2 := by
    intro i v hv hvL
    have h := norm_kirchhoffBoxFace_le k u p _ _ hab i v hv C
      (fun y hy hyi => hpt i y hy (by rw [hyi, hvL]))
    have hprod : ∏ j : Fin 2, (halfSpaceBoxUpper L (i.succAbove j) -
        halfSpaceBoxLower c L (i.succAbove j)) ≤ (2 * L) ^ 2 := by
      calc _ ≤ ∏ _j : Fin 2, (2 * L) :=
            Finset.prod_le_prod₀ (fun j _ => (halfSpaceBox_side c L hLc _).1)
              (fun j _ => (halfSpaceBox_side c L hLc _).2)
        _ = (2 * L) ^ 2 := by simp
    have hC0 : 0 ≤ C := by positivity
    exact h.trans (mul_le_mul_of_nonneg_left hprod hC0)
  have hc1 := neg_abs_le c
  have hc2 := le_abs_self c
  have f1 := hface 0 L (by simp [halfSpaceBoxLower, halfSpaceBoxUpper]; linarith)
    (abs_of_pos hL0)
  have f2 := hface 0 (-L) (by simp [halfSpaceBoxLower, halfSpaceBoxUpper]; linarith)
    (by rw [abs_neg, abs_of_pos hL0])
  have f3 := hface 1 L (by simp [halfSpaceBoxLower, halfSpaceBoxUpper]; linarith)
    (abs_of_pos hL0)
  have f4 := hface 1 (-L) (by simp [halfSpaceBoxLower, halfSpaceBoxUpper]; linarith)
    (by rw [abs_neg, abs_of_pos hL0])
  have f5 := hface 2 L (by simp [halfSpaceBoxLower, halfSpaceBoxUpper]; linarith)
    (abs_of_pos hL0)
  have hval : C * (2 * L) ^ 2 = 2 * (ε + Mp * K / L) / π := by
    rw [hC]; field_simp
  have hMK : Mp * K / L ≤ ε := by
    rw [div_le_iff₀ hL0]
    have := (div_le_iff₀ hε).1 hLM
    linarith
  have hπ : 3 < π := Real.pi_gt_three
  have hbound : 2 * (ε + Mp * K / L) / π < η / 5 := by
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith
  rw [dist_zero_right, kirchhoffScreenRemainder]
  simp only [halfSpaceBoxUpper, halfSpaceBoxLower] at f1 f2 f3 f4 f5 ⊢
  have e1 : (![L, L, L] : Fin 3 → ℝ) 0 = L := rfl
  have e2 : (![-L, -L, c] : Fin 3 → ℝ) 0 = -L := rfl
  have e3 : (![L, L, L] : Fin 3 → ℝ) 1 = L := rfl
  have e4 : (![-L, -L, c] : Fin 3 → ℝ) 1 = -L := rfl
  have e5 : (![L, L, L] : Fin 3 → ℝ) 2 = L := rfl
  rw [e1, e2, e3, e4, e5]
  rw [hval] at f1 f2 f3 f4 f5
  calc _ ≤ ‖kirchhoffBoxFace k u p ![-L, -L, c] ![L, L, L] 0 L‖ +
          ‖kirchhoffBoxFace k u p ![-L, -L, c] ![L, L, L] 0 (-L)‖ +
          (‖kirchhoffBoxFace k u p ![-L, -L, c] ![L, L, L] 1 L‖ +
          ‖kirchhoffBoxFace k u p ![-L, -L, c] ![L, L, L] 1 (-L)‖) +
          ‖kirchhoffBoxFace k u p ![-L, -L, c] ![L, L, L] 2 L‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        · refine (norm_add_le _ _).trans ?_
          gcongr <;> exact norm_sub_le _ _
    _ < η := by linarith

/-- **Kirchhoff's integral for the half-space.** Let `u` be `C²` on `ℝ³`, solve `Δu + k²u = 0`
in the half-space `x₂ ≥ c`, decay like `M/|x|` and satisfy the gradient Sommerfeld radiation
condition there. Then for every observation point `(x, c + z)`, `z > 0`, the Kirchhoff screen
integrals of the exact traces of `u` and `∂₂u` over the rectangles `[-L, L]²` of the screen
`x₂ = c` converge to `u(x, c + z)` as `L → ∞`. -/
theorem kirchhoff_halfspace_screen_tendsto (k z c : ℝ) (hz : 0 < z) (u : E3 → ℂ)
    (x : ScreenPlane) (hu : ContDiff ℝ 2 u)
    (hHelmholtz : ∀ y : E3, c ≤ y 2 → kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (hDecay : ∃ M R₀ : ℝ, ∀ y : E3, c ≤ y 2 → R₀ ≤ ‖y‖ → ‖u y‖ ≤ M / ‖y‖)
    (hSommerfeld : ∀ ε > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ∀ i : Fin 3,
      ‖kirchhoffPartial3 u i y - (k : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) * u y‖ ≤
        ε / ‖y‖) :
    Tendsto (fun L : ℝ =>
      kirchhoffField k z (screenRect (halfSpaceBoxLower c L) (halfSpaceBoxUpper L))
        (fun r => u (screenPoint3 c r)) (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x)
      atTop (𝓝 (u (screenPoint3 (c + z) x))) := by
  have hrem := kirchhoffScreenRemainder_tendsto_zero k c u (screenPoint3 (c + z) x)
    hDecay hSommerfeld
  have hlim : Tendsto (fun L : ℝ => u (screenPoint3 (c + z) x) -
      kirchhoffScreenRemainder k u (screenPoint3 (c + z) x) (halfSpaceBoxLower c L)
        (halfSpaceBoxUpper L)) atTop (𝓝 (u (screenPoint3 (c + z) x))) := by
    simpa using (tendsto_const_nhds (x := u (screenPoint3 (c + z) x))).sub hrem
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max (max |x 0| |x 1|) (c + z))] with L hL
  simp only [max_lt_iff] at hL
  obtain ⟨⟨h0, h1⟩, h2⟩ := hL
  have hlow2 : halfSpaceBoxLower c L 2 = c := rfl
  have hrep := kirchhoff_box_screen_representation k z hz u x (halfSpaceBoxLower c L)
    (halfSpaceBoxUpper L) hu
    (by
      have := abs_lt.1 h0
      exact ⟨by simpa [halfSpaceBoxLower] using this.1, by simpa [halfSpaceBoxUpper] using this.2⟩)
    (by
      have := abs_lt.1 h1
      exact ⟨by simpa [halfSpaceBoxLower] using this.1, by simpa [halfSpaceBoxUpper] using this.2⟩)
    (by rw [hlow2]; simpa [halfSpaceBoxUpper] using h2)
    (fun y hy => hHelmholtz y (by simpa [halfSpaceBoxLower] using (hy 2).1))
  rw [hlow2] at hrep
  rw [hrep]
  ring

end Coelestis.Electromagnetism
