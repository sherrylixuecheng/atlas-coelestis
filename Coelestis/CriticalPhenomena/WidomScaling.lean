import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# CP-10 · Widom scaling hypothesis and the scaling relations among critical exponents (proof)

Proofs of the statements in `CoelestisStatements/CriticalPhenomena/WidomScaling.lean`, under the
same names. Catalogue id CP-10.

The exponent formulas `widomAlpha` … `widomDelta` are definitions; the scaling equalities are
identities about them, and the power laws for `f(t, 0)`, `C`, `M`, `χ` and the critical isotherm
are derived from the homogeneity hypothesis (see the statement file for the full scope). The
critical-isotherm theorem is restricted to `0 < a_h < 1`, where `δ` is finite and positive.

**Proof sketch.**
* Scaling equalities: substitute the formulas and clear denominators (`a_t ≠ 0`, `1 − a_h ≠ 0`).
* Derivatives: from `g(c x) = k G(x)` for all `x`, Mathlib's `deriv_comp_mul_left` and
  `deriv_const_mul_field'` give `c g'(c x) = k G'(x)` without any differentiability hypothesis.
  Hence if `F(λ^{a_t} t, λ^{a_h} h) = λ^p F(t, h)` then `∂_h F` scales with power `p − a_h`, and a
  one-variable scaling `g(λ^a x) = λ^p g(x)` passes to `g'` with power `p − a`.
* Power laws: if `g(λ^a x) = λ^p g(x)` for all `λ > 0` and `a > 0`, choose `λ = |x|^{1/a}` and
  apply the law at `±1` to get `g(x) = |x|^{p/a} g(±1)`. The exponents are then
  `1/a_t = 2 − α`, `(1 − 2a_t)/a_t = −α`, `(1 − a_h)/a_t = β`, `(1 − 2a_h)/a_t = −γ` and
  `(1 − a_h)/a_h = 1/δ`.
-/

namespace Coelestis.CriticalPhenomena

/-- Specific-heat exponent `α = 2 − 1/a_t` of the Widom scaling form. -/
noncomputable def widomAlpha (aT : ℝ) : ℝ := 2 - 1 / aT

/-- Magnetization exponent `β = (1 − a_h)/a_t` of the Widom scaling form. -/
noncomputable def widomBeta (aT aH : ℝ) : ℝ := (1 - aH) / aT

/-- Susceptibility exponent `γ = (2 a_h − 1)/a_t` of the Widom scaling form. -/
noncomputable def widomGamma (aT aH : ℝ) : ℝ := (2 * aH - 1) / aT

/-- Critical-isotherm exponent `δ = a_h/(1 − a_h)` of the Widom scaling form. It is finite and
positive in the physical range `0 < a_h < 1` used by `widom_critical_isotherm`. -/
noncomputable def widomDelta (aH : ℝ) : ℝ := aH / (1 - aH)

/-- Magnetization `M(t, h) = −∂f/∂h (t, h)` of a free-energy density `f(t, h)`. -/
noncomputable def scalingMagnetization (f : ℝ → ℝ → ℝ) (t h : ℝ) : ℝ := -deriv (f t) h

/-- Susceptibility `χ(t, h) = ∂M/∂h = −∂²f/∂h² (t, h)`. -/
noncomputable def scalingSusceptibility (f : ℝ → ℝ → ℝ) (t h : ℝ) : ℝ :=
  -deriv (deriv (f t)) h

/-- Zero-field specific heat, up to a positive factor: `C(t) = −∂²f/∂t² (t, 0)`. -/
noncomputable def scalingSpecificHeat (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv (deriv fun s => f s 0) t

/-! ### Scaling lemmas -/

/-- A function with `g(l^a x) = l^p g(x)` for all `l > 0` is a pure power on each half-line. -/
private theorem power_law_of_scaling {g : ℝ → ℝ} {a p : ℝ} (ha : 0 < a)
    (hg : ∀ l : ℝ, 0 < l → ∀ x, g (l ^ a * x) = l ^ p * g x) :
    (∀ x, 0 < x → g x = x ^ (p / a) * g 1) ∧ (∀ x, x < 0 → g x = (-x) ^ (p / a) * g (-1)) := by
  have key : ∀ y : ℝ, 0 < y → (y ^ (1 / a)) ^ a = y ∧ (y ^ (1 / a)) ^ p = y ^ (p / a) := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [← Real.rpow_mul hy.le, one_div_mul_cancel ha.ne', Real.rpow_one]
    · rw [← Real.rpow_mul hy.le, one_div_mul_eq_div]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have := hg (x ^ (1 / a)) (Real.rpow_pos_of_pos hx _) 1
    rwa [(key x hx).1, (key x hx).2, mul_one] at this
  · have hx' : 0 < -x := neg_pos.mpr hx
    have := hg ((-x) ^ (1 / a)) (Real.rpow_pos_of_pos hx' _) (-1)
    rwa [(key _ hx').1, (key _ hx').2, mul_neg_one, neg_neg] at this

/-- Differentiating `g(c x) = k G(x)` gives `c g'(c x) = k G'(x)`; no differentiability is
needed, because Mathlib's `deriv` of a non-differentiable function is `0` on both sides. -/
private theorem deriv_of_scaling {g G : ℝ → ℝ} {c k : ℝ} (hg : ∀ x, g (c * x) = k * G x)
    (x : ℝ) : c * deriv g (c * x) = k * deriv G x := by
  have hfun : (fun y => g (c * y)) = fun y => k * G y := funext hg
  have := congrArg (fun F => deriv F x) hfun
  simpa [deriv_comp_mul_left, deriv_const_mul_field'] using this

/-- Scaling of `g` with exponent `p` (in `x ↦ l^a x`) passes to `g'` with exponent `p − a`. -/
private theorem deriv_scaling_one {g : ℝ → ℝ} {a p : ℝ}
    (hg : ∀ l : ℝ, 0 < l → ∀ x, g (l ^ a * x) = l ^ p * g x) :
    ∀ l : ℝ, 0 < l → ∀ x, deriv g (l ^ a * x) = l ^ (p - a) * deriv g x := by
  intro l hl x
  have hla : l ^ a ≠ 0 := (Real.rpow_pos_of_pos hl a).ne'
  have := deriv_of_scaling (hg l hl) x
  rw [Real.rpow_sub hl]
  field_simp
  linarith [this]

/-- Two-variable version: scaling of `F(t, h)` with exponent `p` passes to `∂_h F` with
exponent `p − a_h`. -/
private theorem deriv_scaling_two {F : ℝ → ℝ → ℝ} {aT aH p : ℝ}
    (hF : ∀ l : ℝ, 0 < l → ∀ t h : ℝ, F (l ^ aT * t) (l ^ aH * h) = l ^ p * F t h) :
    ∀ l : ℝ, 0 < l → ∀ t h : ℝ,
      deriv (F (l ^ aT * t)) (l ^ aH * h) = l ^ (p - aH) * deriv (F t) h := by
  intro l hl t h
  have hla : l ^ aH ≠ 0 := (Real.rpow_pos_of_pos hl aH).ne'
  have := deriv_of_scaling (g := F (l ^ aT * t)) (G := F t) (fun x => hF l hl t x) h
  rw [Real.rpow_sub hl]
  field_simp
  linarith [this]

/-- The homogeneity hypothesis written with exponent `1`. -/
private theorem hom_rpow {f : ℝ → ℝ → ℝ} {aT aH : ℝ}
    (hHom : ∀ l : ℝ, 0 < l → ∀ t h : ℝ, f (l ^ aT * t) (l ^ aH * h) = l * f t h) :
    ∀ l : ℝ, 0 < l → ∀ t h : ℝ, f (l ^ aT * t) (l ^ aH * h) = l ^ (1 : ℝ) * f t h := by
  intro l hl t h; rw [Real.rpow_one]; exact hHom l hl t h

/-- Negation preserves a scaling law. -/
private theorem neg_scaling {g : ℝ → ℝ} {a p : ℝ}
    (hg : ∀ l : ℝ, 0 < l → ∀ x, g (l ^ a * x) = l ^ p * g x) :
    ∀ l : ℝ, 0 < l → ∀ x, (fun y => -g y) (l ^ a * x) = l ^ p * (fun y => -g y) x := by
  intro l hl x; simp only [hg l hl x, mul_neg]

/-- **Rushbrooke scaling equality** `α + 2β + γ = 2` for the Widom exponents. -/
theorem widom_rushbrooke {aT aH : ℝ} (hT : 0 < aT) :
    widomAlpha aT + 2 * widomBeta aT aH + widomGamma aT aH = 2 := by
  have hne : aT ≠ 0 := hT.ne'
  unfold widomAlpha widomBeta widomGamma
  field_simp
  ring

/-- **Widom scaling equality** `γ = β (δ − 1)`. -/
theorem widom_gamma_eq {aT aH : ℝ} (hT : 0 < aT) (hH1 : aH < 1) :
    widomGamma aT aH = widomBeta aT aH * (widomDelta aH - 1) := by
  have hne : 1 - aH ≠ 0 := by linarith
  unfold widomGamma widomBeta widomDelta
  field_simp
  ring

/-- **Griffiths scaling equality** `α + β (1 + δ) = 2`. -/
theorem widom_griffiths {aT aH : ℝ} (hT : 0 < aT) (hH1 : aH < 1) :
    widomAlpha aT + widomBeta aT aH * (1 + widomDelta aH) = 2 := by
  have hne : 1 - aH ≠ 0 := by linarith
  unfold widomAlpha widomBeta widomDelta
  field_simp
  ring

/-- **Free energy along the zero-field axis.** A Widom-homogeneous free energy satisfies
`f(t, 0) = |t|^{2−α} f(±1, 0)` for `t` of either fixed sign. -/
theorem widom_freeEnergy_power_law {f : ℝ → ℝ → ℝ} {aT aH : ℝ} (hT : 0 < aT)
    (hHom : ∀ l : ℝ, 0 < l → ∀ t h : ℝ, f (l ^ aT * t) (l ^ aH * h) = l * f t h) :
    (∀ t, 0 < t → f t 0 = t ^ (2 - widomAlpha aT) * f 1 0) ∧
      (∀ t, t < 0 → f t 0 = (-t) ^ (2 - widomAlpha aT) * f (-1) 0) := by
  have hg : ∀ l : ℝ, 0 < l → ∀ x, (fun s => f s 0) (l ^ aT * x) = l ^ (1 : ℝ) * (fun s => f s 0) x := by
    intro l hl x
    simpa using hom_rpow hHom l hl x 0
  have hexp : (1 : ℝ) / aT = 2 - widomAlpha aT := by unfold widomAlpha; ring
  rw [← hexp]
  exact power_law_of_scaling hT hg

/-- **Specific heat exponent.** `C(t) = |t|^{−α} C(±1)` for `t` of either fixed sign. -/
theorem widom_specificHeat_power_law {f : ℝ → ℝ → ℝ} {aT aH : ℝ} (hT : 0 < aT)
    (hHom : ∀ l : ℝ, 0 < l → ∀ t h : ℝ, f (l ^ aT * t) (l ^ aH * h) = l * f t h) :
    (∀ t, 0 < t → scalingSpecificHeat f t = t ^ (-widomAlpha aT) * scalingSpecificHeat f 1) ∧
      (∀ t, t < 0 →
        scalingSpecificHeat f t = (-t) ^ (-widomAlpha aT) * scalingSpecificHeat f (-1)) := by
  have hg : ∀ l : ℝ, 0 < l → ∀ x, (fun s => f s 0) (l ^ aT * x) = l ^ (1 : ℝ) * (fun s => f s 0) x := by
    intro l hl x
    simpa using hom_rpow hHom l hl x 0
  have h2 := neg_scaling (deriv_scaling_one (g := deriv fun s => f s 0)
    (deriv_scaling_one (g := fun s => f s 0) hg))
  have hexp : (1 - aT - aT) / aT = -widomAlpha aT := by
    unfold widomAlpha; field_simp; ring
  rw [← hexp]
  exact power_law_of_scaling (g := fun t => -deriv (deriv fun s => f s 0) t) hT h2

/-- **Magnetization exponent.** `M(t, 0) = |t|^β M(±1, 0)` for `t` of either fixed sign; the
spontaneous magnetization is the branch `t < 0`. -/
theorem widom_magnetization_power_law {f : ℝ → ℝ → ℝ} {aT aH : ℝ} (hT : 0 < aT)
    (hHom : ∀ l : ℝ, 0 < l → ∀ t h : ℝ, f (l ^ aT * t) (l ^ aH * h) = l * f t h) :
    (∀ t, 0 < t →
        scalingMagnetization f t 0 = t ^ widomBeta aT aH * scalingMagnetization f 1 0) ∧
      (∀ t, t < 0 →
        scalingMagnetization f t 0 = (-t) ^ widomBeta aT aH * scalingMagnetization f (-1) 0) := by
  have h1 := deriv_scaling_two (F := f) (hom_rpow hHom)
  have hg : ∀ l : ℝ, 0 < l → ∀ x, (fun s => deriv (f s) 0) (l ^ aT * x) =
      l ^ (1 - aH) * (fun s => deriv (f s) 0) x := by
    intro l hl x
    simpa using h1 l hl x 0
  exact power_law_of_scaling (g := fun s => -deriv (f s) 0) hT
    (neg_scaling (g := fun s => deriv (f s) 0) hg)

/-- **Susceptibility exponent.** `χ(t, 0) = |t|^{−γ} χ(±1, 0)` for `t` of either fixed sign. -/
theorem widom_susceptibility_power_law {f : ℝ → ℝ → ℝ} {aT aH : ℝ} (hT : 0 < aT)
    (hHom : ∀ l : ℝ, 0 < l → ∀ t h : ℝ, f (l ^ aT * t) (l ^ aH * h) = l * f t h) :
    (∀ t, 0 < t → scalingSusceptibility f t 0 =
        t ^ (-widomGamma aT aH) * scalingSusceptibility f 1 0) ∧
      (∀ t, t < 0 → scalingSusceptibility f t 0 =
        (-t) ^ (-widomGamma aT aH) * scalingSusceptibility f (-1) 0) := by
  have h2 := deriv_scaling_two (F := fun t h => deriv (f t) h)
    (deriv_scaling_two (F := f) (hom_rpow hHom))
  have hg : ∀ l : ℝ, 0 < l → ∀ x, (fun s => deriv (deriv (f s)) 0) (l ^ aT * x) =
      l ^ (1 - aH - aH) * (fun s => deriv (deriv (f s)) 0) x := by
    intro l hl x
    simpa using h2 l hl x 0
  have hexp : (1 - aH - aH) / aT = -widomGamma aT aH := by unfold widomGamma; ring
  rw [← hexp]
  exact power_law_of_scaling (g := fun s => -deriv (deriv (f s)) 0) hT
    (neg_scaling (g := fun s => deriv (deriv (f s)) 0) hg)

/-- **Critical isotherm exponent.** For `0 < a_h < 1`, `δ` is finite and positive. At `t = 0`,
`M(0, h) = |h|^{1/δ} M(0, ±1)` for `h` of either fixed sign. -/
theorem widom_critical_isotherm {f : ℝ → ℝ → ℝ} {aT aH : ℝ}
    (hH0 : 0 < aH) (hH1 : aH < 1)
    (hHom : ∀ l : ℝ, 0 < l → ∀ t h : ℝ, f (l ^ aT * t) (l ^ aH * h) = l * f t h) :
    (∀ h, 0 < h → scalingMagnetization f 0 h =
        h ^ (1 / widomDelta aH) * scalingMagnetization f 0 1) ∧
      (∀ h, h < 0 → scalingMagnetization f 0 h =
        (-h) ^ (1 / widomDelta aH) * scalingMagnetization f 0 (-1)) := by
  have h1 := deriv_scaling_two (F := f) (hom_rpow hHom)
  have hg : ∀ l : ℝ, 0 < l → ∀ x, (fun y => deriv (f 0) y) (l ^ aH * x) =
      l ^ (1 - aH) * (fun y => deriv (f 0) y) x := by
    intro l hl x
    simpa using h1 l hl 0 x
  have hden : 1 - aH ≠ 0 := by linarith
  have hexp : (1 - aH) / aH = 1 / widomDelta aH := by
    unfold widomDelta
    field_simp [hH0.ne', hden]
  rw [← hexp]
  exact power_law_of_scaling (g := fun y => -deriv (f 0) y) hH0
    (neg_scaling (g := fun y => deriv (f 0) y) hg)

end Coelestis.CriticalPhenomena
