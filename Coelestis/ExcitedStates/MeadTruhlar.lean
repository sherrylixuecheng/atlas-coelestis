import QM.Finite.ConicalIntersection
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

/-!
# ES-11 · Mead–Truhlar potential on the two-level conical-intersection loop

The electronic Hamiltonian is the real symmetric two-level model from ES-06 restricted to
the nuclear circle, with electronic space complexified. In the upper electronic channel,
the real half-angle eigenvector can be multiplied by `exp(iθ/2)` to obtain a periodic complex
eigenvector. We use the equivalent full-angle expression to compute the connection
`A = i⟨χ, χ'⟩ = -1/2`. For the kinetic operator `-∂²` in the angle and a C² nuclear amplitude,
projection onto this state gives `-(∂ - iA)² + 1/4`. The constant is the diagonal scalar
correction for this model. The positive angular kinetic prefactor has been set to one.

The result concerns a fixed circular path and a single retained channel. Radial motion,
general conical intersections, nuclear permutation symmetry and operator domains are outside
the formalization.
-/

namespace Coelestis.ExcitedStates

open Matrix Complex
open scoped Matrix
open Filter Topology

/-- The single-valued complex upper state, equal to
`exp(iθ/2) (cos(θ/2), sin(θ/2))`. -/
noncomputable def meadTruhlarState (θ : ℝ) : Fin 2 → ℂ :=
  let z := exp ((θ : ℂ) * I)
  ![(1 + z) / 2, I * (1 - z) / 2]

/-- Electronic inner product in the two-component orthonormal coordinate basis. -/
def meadTruhlarInner (u v : Fin 2 → ℂ) : ℂ :=
  (fun j => starRingEnd ℂ (u j)) ⬝ᵥ v

/-- Angular component of the geometric vector potential, in units with ħ = 1. -/
noncomputable def meadTruhlarConnection (θ : ℝ) : ℂ :=
  I * meadTruhlarInner (meadTruhlarState θ)
    (fun j => deriv (fun s => meadTruhlarState s j) θ)

/-- Covariant angular derivative in the chosen complex gauge. -/
noncomputable def meadTruhlarAngularDerivative (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  deriv f θ + I / 2 * f θ

private lemma circlePhase_norm (θ : ℝ) :
    starRingEnd ℂ (exp ((θ : ℂ) * I)) * exp ((θ : ℂ) * I) = 1 := by
  rw [RCLike.conj_mul, norm_exp_mul_I]
  simp

/-- The complex electronic state is periodic, normalized, and belongs to the upper
eigenvalue `+1` of the same real two-level Hamiltonian as ES-06. -/
theorem meadTruhlarState_spec :
    Function.Periodic meadTruhlarState (2 * Real.pi) ∧ ∀ θ : ℝ,
    meadTruhlarInner (meadTruhlarState θ) (meadTruhlarState θ) = 1 ∧
      (QM.Finite.twoLevel 0 (Real.cos θ) (Real.sin θ)).map ((↑) : ℝ → ℂ) *ᵥ
        meadTruhlarState θ = meadTruhlarState θ := by
  constructor
  · intro θ
    have h := exp_mul_I_periodic (θ : ℂ)
    change exp (((θ : ℂ) + 2 * (Real.pi : ℂ)) * I) = exp ((θ : ℂ) * I) at h
    unfold meadTruhlarState
    push_cast
    rw [h]
  · intro θ
    constructor
    · have h := circlePhase_norm θ
      simp only [meadTruhlarInner, meadTruhlarState, vec2_dotProduct, cons_val_zero,
        cons_val_one, map_div₀, map_ofNat, map_add, map_sub, map_mul, map_one, conj_I]
      linear_combination (1 / 2 : ℂ) * h -
        (1 - starRingEnd ℂ (exp ((θ : ℂ) * I))) * (1 - exp ((θ : ℂ) * I)) / 4 * I_sq
    · funext j
      have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      have hz : exp ((θ : ℂ) * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
        rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
      let c : ℂ := Real.cos θ
      let d : ℂ := Real.sin θ
      let z := exp ((θ : ℂ) * I)
      simp only [mulVec, vec2_dotProduct]
      fin_cases j
      · change ((0 + Real.cos θ : ℝ) : ℂ) * ((1 + z) / 2) +
          d * (I * (1 - z) / 2) = (1 + z) / 2
        rw [zero_add, show z = c + d * I from hz]
        linear_combination (1 / 2 : ℂ) * h - d ^ 2 / 2 * I_sq
      · change d * ((1 + z) / 2) + ((0 - Real.cos θ : ℝ) : ℂ) *
          (I * (1 - z) / 2) = I * (1 - z) / 2
        rw [zero_sub, ofReal_neg, show z = c + d * I from hz]
        linear_combination I / 2 * h + d * (c + 1) / 2 * I_sq

private lemma circlePhase_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun s : ℝ => exp ((s : ℂ) * I)) (exp ((θ : ℂ) * I) * I) θ := by
  simpa only [id_eq, ofReal_one, one_mul] using
    (((hasDerivAt_id θ).ofReal_comp).mul_const I).cexp

private lemma meadTruhlarState_hasDerivAt (θ : ℝ) (j : Fin 2) :
    HasDerivAt (fun s => meadTruhlarState s j)
      (![I / 2, 1 / 2] j * exp ((θ : ℂ) * I)) θ := by
  have hz := circlePhase_hasDerivAt θ
  fin_cases j
  · change HasDerivAt (fun s : ℝ => (1 + exp ((s : ℂ) * I)) / 2)
      (I / 2 * exp ((θ : ℂ) * I)) θ
    convert (hz.const_add 1).div_const 2 using 1
    ring
  · change HasDerivAt (fun s : ℝ => I * (1 - exp ((s : ℂ) * I)) / 2)
      (1 / 2 * exp ((θ : ℂ) * I)) θ
    convert ((hz.const_sub 1).const_mul I).div_const 2 using 1
    linear_combination exp ((θ : ℂ) * I) / 2 * I_sq

private lemma meadTruhlarInner_deriv (θ : ℝ) :
    meadTruhlarInner (meadTruhlarState θ)
      (fun j => deriv (fun s => meadTruhlarState s j) θ) = I / 2 := by
  have h := circlePhase_norm θ
  simp only [meadTruhlarInner, vec2_dotProduct]
  rw [(meadTruhlarState_hasDerivAt θ 0).deriv, (meadTruhlarState_hasDerivAt θ 1).deriv]
  simp only [meadTruhlarState, cons_val_zero, cons_val_one,
    map_div₀, map_ofNat, map_add, map_sub, map_mul, map_one, conj_I]
  linear_combination I / 2 * h

/-- The periodic complex gauge carries the real angular potential `A = -1/2`. -/
theorem meadTruhlarConnection_eq (θ : ℝ) : meadTruhlarConnection θ = -(1 / 2 : ℂ) := by
  rw [meadTruhlarConnection, meadTruhlarInner_deriv]
  linear_combination I_sq / 2

/-- Exact projected angular kinetic energy for the retained upper electronic channel. -/
theorem meadTruhlar_projectedAngularKinetic (f : ℝ → ℂ) (θ : ℝ)
    (hf : ContDiffAt ℝ 2 f θ) :
    -meadTruhlarInner (meadTruhlarState θ)
      (fun j => deriv (deriv (fun s => f s * meadTruhlarState s j)) θ) =
        -meadTruhlarAngularDerivative (meadTruhlarAngularDerivative f) θ + f θ / 4 := by
  have hf1 := hf.differentiableAt (by decide)
  have hf2 := (hf.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hProduct (j : Fin 2) :
      deriv (deriv (fun s => f s * meadTruhlarState s j)) θ =
        deriv (deriv f) θ * meadTruhlarState θ j +
          2 * deriv f θ * deriv (fun s => meadTruhlarState s j) θ +
          (I * f θ) * deriv (fun s => meadTruhlarState s j) θ := by
    let g := fun s => meadTruhlarState s j
    let a := ![I / 2, 1 / 2] j
    have hg (s : ℝ) : HasDerivAt g (a * exp ((s : ℂ) * I)) s :=
      meadTruhlarState_hasDerivAt s j
    have hProduct1 : deriv (fun s => f s * g s) =ᶠ[𝓝 θ]
        (fun s => deriv f s * g s + f s * (a * exp ((s : ℂ) * I))) := by
      filter_upwards [hf.eventually (by decide)] with s hs
      exact ((hs.differentiableAt (by decide)).hasDerivAt.mul (hg s)).deriv
    have hProduct2 :=
      (hf2.hasDerivAt.fun_mul (hg θ)).fun_add
        (hf1.hasDerivAt.fun_mul ((circlePhase_hasDerivAt θ).const_mul a))
    change deriv (deriv (fun s => f s * g s)) θ =
      deriv (deriv f) θ * g θ + 2 * deriv f θ * deriv g θ + (I * f θ) * deriv g θ
    rw [hProduct1.deriv_eq, hProduct2.deriv, (hg θ).deriv]
    ring
  have hProject :
      meadTruhlarInner (meadTruhlarState θ)
        (fun j => deriv (deriv f) θ * meadTruhlarState θ j +
          2 * deriv f θ * deriv (fun s => meadTruhlarState s j) θ +
          (I * f θ) * deriv (fun s => meadTruhlarState s j) θ) =
      deriv (deriv f) θ * meadTruhlarInner (meadTruhlarState θ) (meadTruhlarState θ) +
        (2 * deriv f θ + I * f θ) * meadTruhlarInner (meadTruhlarState θ)
          (fun j => deriv (fun s => meadTruhlarState s j) θ) := by
    simp only [meadTruhlarInner, vec2_dotProduct]
    ring
  have hCov : deriv (meadTruhlarAngularDerivative f) θ =
      deriv (deriv f) θ + I / 2 * deriv f θ :=
    (hf2.hasDerivAt.fun_add (hf1.hasDerivAt.const_mul (I / 2))).deriv
  rw [funext hProduct, hProject, (meadTruhlarState_spec.2 θ).1, meadTruhlarInner_deriv]
  rw [meadTruhlarAngularDerivative, hCov, meadTruhlarAngularDerivative]
  linear_combination -f θ / 4 * I_sq

end Coelestis.ExcitedStates
