import Coelestis.ParticlePhysics.AxialAnomalyFujikawa
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# PP-10 · Local Abelian descent of the four-dimensional anomaly density

For a real `C²` Abelian potential in coordinates on `ℝ⁴`, the field
strength is its antisymmetric first derivative. Symmetry of the second
derivative gives the Abelian Bianchi identity. Taking the divergence of
the coordinate current from `A ∧ dA` then gives twice
`F₀₁F₂₃ − F₀₂F₁₃ + F₀₃F₁₂`. With the orientation and coefficient already
used by `wardDensityFour`, this identifies the classical background
density at each point, including nonconstant fields. It constructs a
Chern–Simons current, whose role is distinct from the quantum axial
current. The Fujikawa identity and local heat-kernel expansion remain
separate analytic inputs.
-/

set_option autoImplicit false
open scoped BigOperators Matrix

namespace Coelestis.ParticlePhysics

local notation "Point₄" => (Fin 4 → ℝ)

/-- Coordinate derivative along the indicated basis vector. -/
noncomputable def abjPartial (μ : Fin 4) (f : Point₄ → ℝ) (x : Point₄) : ℝ :=
  fderiv ℝ f x (Pi.single μ 1)

/-- The Abelian field strength of a smooth real potential. -/
noncomputable def abjAbelianField (A : Fin 4 → Point₄ → ℝ) (μ ν : Fin 4) (x : Point₄) : ℝ :=
  abjPartial μ (A ν) x - abjPartial ν (A μ) x

/-- The coordinate current dual to `A ∧ dA`, with positive coordinate orientation. -/
noncomputable def abjChernSimonsCurrent (A : Fin 4 → Point₄ → ℝ) (μ : Fin 4) (x : Point₄) : ℝ :=
  let F (i j : Fin 4) := abjAbelianField A i j x
  ![A 1 x * F 2 3 - A 2 x * F 1 3 + A 3 x * F 1 2,
    A 2 x * F 0 3 - A 0 x * F 2 3 - A 3 x * F 0 2,
    A 0 x * F 1 3 - A 1 x * F 0 3 + A 3 x * F 0 1,
    A 1 x * F 0 2 - A 0 x * F 1 2 - A 2 x * F 0 1] μ

private theorem abj_partial_differentiable {x : Point₄} {f : Point₄ → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (μ : Fin 4) : DifferentiableAt ℝ (abjPartial μ f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

private theorem abj_partial_sub {x : Point₄} {f g : Point₄ → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin 4) :
    abjPartial μ (fun y => f y - g y) x = abjPartial μ f x - abjPartial μ g x := by
  simp only [abjPartial, fderiv_fun_sub hf hg, _root_.sub_apply]

private theorem abj_partial_add {x : Point₄} {f g : Point₄ → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin 4) :
    abjPartial μ (fun y => f y + g y) x = abjPartial μ f x + abjPartial μ g x := by
  simp only [abjPartial, fderiv_fun_add hf hg, _root_.add_apply]

private theorem abj_partial_mul {x : Point₄} {f g : Point₄ → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin 4) :
    abjPartial μ (fun y => f y * g y) x = f x * abjPartial μ g x + g x * abjPartial μ f x := by
  simp only [abjPartial, fderiv_fun_mul hf hg, _root_.add_apply, _root_.smul_apply, smul_eq_mul]

/-- The Abelian Bianchi identity for the curl of a `C²` potential. -/
theorem abj_abelian_bianchi (A : Fin 4 → Point₄ → ℝ) (x : Point₄)
    (hSmooth : ∀ i, ContDiffAt ℝ 2 (A i) x) (μ ν ρ : Fin 4) :
    abjPartial μ (abjAbelianField A ν ρ) x - abjPartial ν (abjAbelianField A μ ρ) x +
      abjPartial ρ (abjAbelianField A μ ν) x = 0 := by
  have hMixed (i j k : Fin 4) :
      abjPartial i (abjPartial j (A k)) x = abjPartial j (abjPartial i (A k)) x := by
    have hD := ((hSmooth k).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    change fderiv ℝ (fun y => fderiv ℝ (A k) y (Pi.single j 1)) x (Pi.single i 1) =
      fderiv ℝ (fun y => fderiv ℝ (A k) y (Pi.single i 1)) x (Pi.single j 1)
    simp only [fderiv_clm_apply hD (differentiableAt_const _), fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    exact ((hSmooth k).isSymmSndFDerivAt (by simp)).eq _ _
  have hExpand (i j k : Fin 4) : abjPartial i (abjAbelianField A j k) x =
      abjPartial i (abjPartial j (A k)) x - abjPartial i (abjPartial k (A j)) x :=
    abj_partial_sub (abj_partial_differentiable (hSmooth k) j)
      (abj_partial_differentiable (hSmooth j) k) i
  rw [hExpand μ ν ρ, hExpand ν μ ρ, hExpand ρ μ ν,
    hMixed μ ν ρ, hMixed μ ρ ν, hMixed ν ρ μ]
  ring

/-- The classical divergence is the background term of the four-dimensional Ward density. -/
theorem abj_abelian_chern_simons_divergence (e : ℝ) (A : Fin 4 → Point₄ → ℝ) (x : Point₄)
    (hSmooth : ∀ i, ContDiffAt ℝ 2 (A i) x) :
    ((-(e ^ 2 / (4 * Real.pi ^ 2)) * ∑ μ, abjPartial μ (abjChernSimonsCurrent A μ) x : ℝ) : ℂ) =
      wardDensityFour e (fun μ ν => (abjAbelianField A μ ν x : ℂ)) := by
  have hDA (i : Fin 4) : DifferentiableAt ℝ (A i) x := (hSmooth i).differentiableAt (by norm_num)
  have hDF (i j : Fin 4) : DifferentiableAt ℝ (abjAbelianField A i j) x :=
    (abj_partial_differentiable (hSmooth j) i).sub (abj_partial_differentiable (hSmooth i) j)
  have hDProduct (i j k : Fin 4) :
      DifferentiableAt ℝ (fun y => A i y * abjAbelianField A j k y) x :=
    (hDA i).mul (hDF j k)
  have hDSub (i j k r s t : Fin 4) : DifferentiableAt ℝ
      (fun y => A i y * abjAbelianField A j k y - A r y * abjAbelianField A s t y) x :=
    (hDProduct i j k).sub (hDProduct r s t)
  have hDiv : (∑ μ, abjPartial μ (abjChernSimonsCurrent A μ) x) =
      2 * (abjAbelianField A 0 1 x * abjAbelianField A 2 3 x -
        abjAbelianField A 0 2 x * abjAbelianField A 1 3 x +
        abjAbelianField A 0 3 x * abjAbelianField A 1 2 x) := by
    have h0 := abj_abelian_bianchi A x hSmooth 1 2 3
    have h1 := abj_abelian_bianchi A x hSmooth 0 2 3
    have h2 := abj_abelian_bianchi A x hSmooth 0 1 3
    have h3 := abj_abelian_bianchi A x hSmooth 0 1 2
    change (∑ μ, abjPartial μ (fun y => abjChernSimonsCurrent A μ y) x) = _
    simp [Fin.sum_univ_four, abjChernSimonsCurrent]
    simp (disch := first | apply hDSub | apply hDProduct | apply hDA | apply hDF) only
      [abj_partial_add, abj_partial_sub, abj_partial_mul]
    simp only [abjAbelianField] at h0 h1 h2 h3 ⊢
    linear_combination -(A 0 x) * h0 + (A 1 x) * h1 - (A 2 x) * h2 + (A 3 x) * h3
  have hField : (fun μ ν => (abjAbelianField A μ ν x : ℂ)) =
      fieldTensor (abjAbelianField A 0 1 x) (abjAbelianField A 0 2 x) (abjAbelianField A 0 3 x)
        (abjAbelianField A 1 2 x) (abjAbelianField A 1 3 x) (abjAbelianField A 2 3 x) := by
    funext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [abjAbelianField, fieldTensor] <;> push_cast <;> ring
  rw [hDiv, hField, wardDensityFour, levi_contraction]
  push_cast
  have hPi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [hPi] <;> ring

end Coelestis.ParticlePhysics
