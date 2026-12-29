import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Physlib.SpaceAndTime.Space.Derivatives.Curl

/-!
# London penetration into a superconducting half-space (CD-18)

Assume the planar, static London equation B'' = B / λ² on x ≥ 0, with
λ > 0 and the field tending to zero in the bulk. The two integrating
factors give the growing and decaying modes. Bulk decay eliminates
the growing mode and the surface value fixes the other coefficient.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Filter Set
open scoped Topology

/-- The half-space field is uniquely determined by its surface value and bulk decay. -/
theorem london_halfspace_decay (B D : ℝ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hB : ∀ x ≥ 0, HasDerivAt B (D x) x)
    (hD : ∀ x ≥ 0, HasDerivAt D (B x / lam ^ 2) x)
    (hbulk : Tendsto B atTop (𝓝 0)) :
    ∀ x ≥ 0, B x = B 0 * Real.exp (-x / lam) := by
  let F (s x : ℝ) := Real.exp (-(s * x) / lam) * (B x + s * lam * D x)
  have hconstant (s : ℝ) (hs : s ^ 2 = 1) (x : ℝ) (hx : 0 ≤ x) :
      F s x = B 0 + s * lam * D 0 := by
    have hderiv (y : ℝ) (hy : 0 ≤ y) : HasDerivAt (F s) 0 y := by
      have he : HasDerivAt (fun z => Real.exp (-(s * z) / lam))
          (Real.exp (-(s * y) / lam) * (-s / lam)) y := by
        simpa only [id_eq, Pi.neg_apply, mul_one] using
          (((hasDerivAt_id y).const_mul s).neg.div_const lam).exp
      have hb : HasDerivAt (fun z => B z + s * lam * D z)
          (D y + s * lam * (B y / lam ^ 2)) y :=
        (hB y hy).add ((hD y hy).const_mul (s * lam))
      have hh := he.mul hb
      have hz : Real.exp (-(s * y) / lam) * (-s / lam) * (B y + s * lam * D y) +
          Real.exp (-(s * y) / lam) * (D y + s * lam * (B y / lam ^ 2)) = 0 := by
        have hne := ne_of_gt hlam
        generalize Real.exp (-(s * y) / lam) = e
        field_simp
        linear_combination -lam * e * D y * hs
      rw [hz] at hh
      exact hh
    have hc := constant_of_has_deriv_right_zero
      (f := F s) (a := 0) (b := x)
      (fun y hy => (hderiv y hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (hderiv y hy.1).hasDerivWithinAt)
      x ⟨hx, le_rfl⟩
    simpa [F] using hc
  have hmode (s : ℝ) (hs : s ^ 2 = 1) (x : ℝ) (hx : 0 ≤ x) :
      B x + s * lam * D x = (B 0 + s * lam * D 0) * Real.exp (s * x / lam) := by
    have hc := hconstant s hs x hx
    unfold F at hc
    rw [neg_div, Real.exp_neg] at hc
    calc
      _ = (Real.exp (s * x / lam) * (Real.exp (s * x / lam))⁻¹) *
          (B x + s * lam * D x) := by rw [mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul]
      _ = _ := by rw [mul_assoc, hc, mul_comm]
  have hsplit (x : ℝ) (hx : 0 ≤ x) :
      2 * B x = (B 0 + lam * D 0) * Real.exp (x / lam) +
        (B 0 - lam * D 0) * Real.exp (-x / lam) := by
    have hp := hmode 1 (by norm_num) x hx
    have hm := hmode (-1) (by norm_num) x hx
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hp hm
    linarith
  have hsmall : Tendsto (fun x : ℝ => Real.exp (-x / lam)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hlam)
    exact h.congr (fun x => by simp only [Function.comp_apply, id_eq, neg_div])
  have hsmall₂ : Tendsto (fun x : ℝ => Real.exp (-x / lam) ^ 2) atTop (𝓝 0) := by
    simpa using hsmall.pow 2
  have hleft : Tendsto (fun x : ℝ => (2 * B x) * Real.exp (-x / lam)) atTop (𝓝 0) := by
    simpa using (hbulk.const_mul 2).mul hsmall
  have hright : Tendsto
      (fun x : ℝ => (B 0 + lam * D 0) + (B 0 - lam * D 0) * Real.exp (-x / lam) ^ 2)
      atTop (𝓝 (B 0 + lam * D 0)) := by
    simpa using tendsto_const_nhds.add (hsmall₂.const_mul (B 0 - lam * D 0))
  have heq : (fun x : ℝ => (2 * B x) * Real.exp (-x / lam)) =ᶠ[atTop]
      (fun x : ℝ => (B 0 + lam * D 0) + (B 0 - lam * D 0) * Real.exp (-x / lam) ^ 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [hsplit x hx, add_mul, mul_assoc, ← Real.exp_add]
    rw [show x / lam + -x / lam = 0 by ring, Real.exp_zero, mul_one]
    ring
  have hzero : B 0 + lam * D 0 = 0 :=
    tendsto_nhds_unique hright (hleft.congr' heq)
  intro x hx
  have hxsplit := hsplit x hx
  rw [hzero, zero_mul, zero_add] at hxsplit
  have hcoef : B 0 - lam * D 0 = 2 * B 0 := by linarith
  rw [hcoef] at hxsplit
  linarith

/-! ### CD-18 restore (appended 2026-12-25, Claude Opus 5.5 medium): from the 3D London equation

Physlib's `Space` (three-dimensional Euclidean space) with its coordinate derivatives,
`Space.curl` and `Space.div`. The planar field `B(p) = f(p₀) ẑ` is divergence free, its curl is
`−f'(x) ŷ` and its double curl is `−f''(x) ẑ`. Hence the London equation
`∇ × ∇ × B = −B/λ²` in the open superconducting half-space `x > 0` is the planar ODE
`f'' = f/λ²`. With `f` of class `C²` on `x > 0`, continuous up to the surface `x = 0` and decaying
into the bulk, `london_halfspace_decay` (applied on `[ε, ∞)` and `ε → 0⁺`) gives
`f(x) = f(0) e^{−x/λ}`. The field outside the superconductor is not constrained. The microscopic
expression for `λ` is outside this result.
-/

/-- The planar London field `B(p) = f(p₀) ẑ` on three-dimensional space. -/
noncomputable def londonPlanarField (f : ℝ → ℝ) (p : Space) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, f (p 0)]

/-- A field depending only on the first coordinate has only an `x`-derivative. -/
private lemma london_deriv_planar (φ : ℝ → ℝ) (p : Space) (hφ : DifferentiableAt ℝ φ (p 0))
    (μ : Fin 3) :
    Space.deriv μ (fun q : Space => φ (q 0)) p = if μ = 0 then deriv φ (p 0) else 0 := by
  have hc : HasFDerivAt (fun q : Space => q 0) (Space.coordCLM 0) p := by
    have h := (Space.coordCLM (d := 3) 0).hasFDerivAt (x := p)
    convert h using 1
    funext q
    simp [Space.coordCLM_apply, Space.coord_apply]
  have h := hφ.hasDerivAt.comp_hasFDerivAt p hc
  rw [Space.deriv_eq, show (fun q : Space => φ (q 0)) = φ ∘ (fun q : Space => q 0) from rfl,
    h.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, Space.coordCLM_apply, Space.coord_apply,
    Space.basis_apply, smul_eq_mul]
  split_ifs <;> simp_all

/-- The curl of a planar field `(a(x), b(x), c(x))` is `(0, −c'(x), b'(x))`. -/
private lemma london_curl_planar (a b c : ℝ → ℝ) (p : Space)
    (ha : DifferentiableAt ℝ a (p 0)) (hb : DifferentiableAt ℝ b (p 0))
    (hc : DifferentiableAt ℝ c (p 0)) :
    Space.curl (fun q : Space => WithLp.toLp 2 ![a (q 0), b (q 0), c (q 0)]) p =
      WithLp.toLp 2 ![0, -deriv c (p 0), deriv b (p 0)] := by
  simp only [Space.curl]
  congr 1
  funext i
  fin_cases i <;>
    simp [london_deriv_planar a p ha, london_deriv_planar b p hb, london_deriv_planar c p hc]

/-- The curl at a point depends only on the field near that point. -/
private lemma london_curl_congr {F F' : Space → EuclideanSpace ℝ (Fin 3)} {p : Space}
    (h : F =ᶠ[𝓝 p] F') : Space.curl F p = Space.curl F' p := by
  have hd : ∀ j : Fin 3, fderiv ℝ (fun x => F x j) p = fderiv ℝ (fun x => F' x j) p :=
    fun j => Filter.EventuallyEq.fderiv_eq
      (h.mono fun x (hx : F x = F' x) => show F x j = F' x j by rw [hx])
  simp only [Space.curl, Space.deriv_eq, hd]

/-- `∇ · (f(x) ẑ) = 0`. -/
theorem london_planar_div (f : ℝ → ℝ) (p : Space) (hf : DifferentiableAt ℝ f (p 0)) :
    Space.div (londonPlanarField f) p = 0 := by
  have hconst : ∀ μ : Fin 3, Space.deriv μ (fun _ : Space => (0 : ℝ)) p = 0 := by
    intro μ; simp [Space.deriv_eq]
  simp [Space.div, londonPlanarField, Fin.sum_univ_three, hconst, london_deriv_planar f p hf]

/-- `∇ × (f(x) ẑ) = −f'(x) ŷ`. -/
theorem london_planar_curl (f : ℝ → ℝ) (p : Space) (hf : DifferentiableAt ℝ f (p 0)) :
    Space.curl (londonPlanarField f) p = WithLp.toLp 2 ![0, -deriv f (p 0), 0] := by
  have h := london_curl_planar (fun _ => 0) (fun _ => 0) f p
    (differentiableAt_const _) (differentiableAt_const _) hf
  simp only [deriv_const'] at h
  exact h

/-- `∇ × ∇ × (f(x) ẑ) = −f''(x) ẑ` when `f` is differentiable near `x` and `f'` at `x`. -/
theorem london_planar_curl_curl (f : ℝ → ℝ) (p : Space)
    (hf : ∀ᶠ y in 𝓝 (p 0), DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (deriv f) (p 0)) :
    Space.curl (Space.curl (londonPlanarField f)) p =
      WithLp.toLp 2 ![0, 0, -deriv (deriv f) (p 0)] := by
  have hev : Space.curl (londonPlanarField f) =ᶠ[𝓝 p]
      fun q : Space => WithLp.toLp 2 ![0, -deriv f (q 0), 0] := by
    have hcont : ContinuousAt (fun q : Space => q 0) p := (Space.eval_continuous 0).continuousAt
    filter_upwards [hcont.eventually hf] with q hq
    exact london_planar_curl f q hq
  rw [london_curl_congr hev]
  have h2 := london_curl_planar (fun _ => (0 : ℝ)) (fun x => -deriv f x) (fun _ => (0 : ℝ)) p
    (differentiableAt_const _) hf'.neg (differentiableAt_const _)
  refine h2.trans ?_
  simp

/-- CD-18 from the three-dimensional London equation: if the planar field `B = f(x) ẑ`
satisfies `∇ × ∇ × B = −B/λ²` in the open half-space `x > 0`, with `f` of class `C²` there,
continuous up to the surface and tending to zero in the bulk, then `B` is divergence free there
and `f(x) = f(0) e^{−x/λ}` for every `x ≥ 0`. -/
theorem london_halfspace_decay_of_curl_curl (f : ℝ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hcont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hLondon : ∀ p : Space, 0 < p 0 →
      Space.curl (Space.curl (londonPlanarField f)) p =
        -(1 / lam ^ 2) • londonPlanarField f p)
    (hbulk : Tendsto f atTop (𝓝 0)) :
    (∀ p : Space, 0 < p 0 → Space.div (londonPlanarField f) p = 0) ∧
      ∀ x ≥ 0, f x = f 0 * Real.exp (-x / lam) := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hdiff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ f x := fun x hx =>
    (hf.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)
  have hf'C : ContDiffOn ℝ 1 (deriv f) (Set.Ioi 0) := hf.deriv_of_isOpen hopen (by norm_num)
  have hdiff' : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (deriv f) x := fun x hx =>
    (hf'C.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)
  -- the planar ODE on `x > 0`
  have hode : ∀ x : ℝ, 0 < x → deriv (deriv f) x = f x / lam ^ 2 := by
    intro x hx
    let p : Space := ⟨![x, 0, 0]⟩
    have hp0 : p 0 = x := rfl
    have hL := hLondon p (by rw [hp0]; exact hx)
    rw [london_planar_curl_curl f p
      (by rw [hp0]; filter_upwards [Ioi_mem_nhds hx] with y hy using hdiff y hy)
      (by rw [hp0]; exact hdiff' x hx)] at hL
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hL
    simp [londonPlanarField, hp0] at h2
    rw [h2, div_eq_inv_mul]
  refine ⟨fun p hp => london_planar_div f p (hdiff _ hp), ?_⟩
  -- decay on `[ε, ∞)` for every `ε > 0`
  have hshift : ∀ ε : ℝ, 0 < ε → ∀ y ≥ 0, f (y + ε) = f ε * Real.exp (-y / lam) := by
    intro ε hε
    have h := london_halfspace_decay (fun y => f (y + ε)) (fun y => deriv f (y + ε)) lam hlam
      (fun y hy => ((hdiff (y + ε) (by linarith)).hasDerivAt).comp_add_const y ε)
      (fun y hy => by
        have hd := ((hdiff' (y + ε) (by linarith)).hasDerivAt).comp_add_const y ε
        rwa [hode (y + ε) (by linarith)] at hd)
      (hbulk.comp (tendsto_atTop_add_const_right _ ε tendsto_id))
    simpa using h
  intro x hx
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  have hlim : Tendsto (fun ε : ℝ => f ε * Real.exp (-(x - ε) / lam)) (𝓝[>] 0)
      (𝓝 (f 0 * Real.exp (-x / lam))) := by
    have he : Tendsto (fun ε : ℝ => Real.exp (-(x - ε) / lam)) (𝓝[>] 0)
        (𝓝 (Real.exp (-(x - 0) / lam))) :=
      ((Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const lam)).tendsto
        0).mono_left nhdsWithin_le_nhds
    have hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      (hcont.mono Set.Ioi_subset_Ici_self).tendsto
    simpa using hf0.mul he
  have hevent : (fun _ : ℝ => f x) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => f ε * Real.exp (-(x - ε) / lam)) := by
    filter_upwards [Ioo_mem_nhdsGT hxpos] with ε hε
    have h := hshift ε hε.1 (x - ε) (by linarith [hε.2])
    simpa using h
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hevent) hlim

end Coelestis.CondensedMatter
