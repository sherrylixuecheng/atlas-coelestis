import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import Mathlib

set_option autoImplicit false

/-!
# Rice configurational current in plane elasticity (EA-38, partial result toward EA-23)

Use Cartesian coordinates with the first axis parallel to the crack.
The two components of the current are W δⱼ₀ − ∑ᵢ σᵢⱼ ∂₀uᵢ.
The local conservation proof uses equilibrium without body forces and the
homogeneous elastic energy chain rule after commuting mixed displacement
partials. Straight traction-free crack faces contribute zero flux.
A contour comparison additionally needs the divergence theorem on the
region between the contours.
-/

namespace Coelestis.Elasticity

open scoped BigOperators

/-- Configurational current for translations in the first coordinate. -/
def riceCurrent (W : ℝ) (stress : Fin 2 → Fin 2 → ℝ) (ux : Fin 2 → ℝ)
    (j : Fin 2) : ℝ :=
  (if j = 0 then W else 0) - ∑ i, stress i j * ux i

/-- The derivative of the first component in x and the derivative of the second
component in y exist and sum to zero under the local equilibrium and chain rule. -/
theorem rice_current_divergence_zero
    {W : Fin 2 → ℝ → ℝ} {stress : Fin 2 → Fin 2 → ℝ → ℝ}
    {ux : Fin 2 → Fin 2 → ℝ → ℝ} {t : ℝ} {Wx : ℝ}
    {ds : Fin 2 → Fin 2 → ℝ} {dux : Fin 2 → Fin 2 → ℝ}
    (hW : HasDerivAt (W 0) Wx t)
    (hs : ∀ i j, HasDerivAt (stress i j) (ds i j) t)
    (hu : ∀ i j, HasDerivAt (ux i j) (dux i j) t)
    (hSameGradient : ∀ i, ux i 0 t = ux i 1 t)
    (hEquil : ∀ i, ds i 0 + ds i 1 = 0)
    (hChain : Wx = ∑ i, (stress i 0 t * dux i 0 + stress i 1 t * dux i 1)) :
    ∃ qx qy, qx + qy = 0 ∧
      HasDerivAt (fun s => riceCurrent (W 0 s) (fun i j => stress i j s)
        (fun i => ux i 0 s) 0) qx t ∧
      HasDerivAt (fun s => riceCurrent (W 1 s) (fun i j => stress i j s)
        (fun i => ux i 1 s) 1) qy t := by
  let rate (i j : Fin 2) := ds i j * ux i j t + stress i j t * dux i j
  have hsum (j : Fin 2) :
      HasDerivAt (fun s => ∑ i : Fin 2, stress i j s * ux i j s) (∑ i, rate i j) t :=
    HasDerivAt.fun_sum fun i _ => (hs i j).mul (hu i j)
  refine ⟨Wx - ∑ i, rate i 0, 0 - ∑ i, rate i 1, ?_, ?_, ?_⟩
  · rw [hChain, zero_sub, ← sub_eq_add_neg, sub_sub, ← Finset.sum_add_distrib]
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro i _
    have h := congrArg (fun x => x * ux i 1 t) (hEquil i)
    dsimp [rate]
    rw [hSameGradient i]
    linear_combination -h
  · convert hW.sub (hsum 0) using 1
    ext s
    simp [riceCurrent, Pi.sub_apply]
  · convert (hasDerivAt_const t (0 : ℝ)).sub (hsum 1) using 1
    ext s
    simp [riceCurrent, Pi.sub_apply]

/-- Each straight traction-free crack face has zero normal flux. -/
theorem rice_current_crack_face_zero (W : ℝ) {stress : Fin 2 → Fin 2 → ℝ}
    (ux : Fin 2 → ℝ) (hTraction : ∀ i, stress i 1 = 0) :
    riceCurrent W stress ux 1 = 0 := by
  simp [riceCurrent, hTraction]

end Coelestis.Elasticity

set_option autoImplicit false

/-!
# EA-38 · Rice current conservation for genuine plane elastic fields

**Theory.** Local conservation of the Rice configurational current (the
integrand of the J-integral, Rice 1968) in a homogeneous hyperelastic body:
`∂ⱼ Pⱼ = 0` with `Pⱼ = W δ₀ⱼ − σᵢⱼ ∂₀uᵢ`, the first axis parallel to the crack.

**Setting.** A displacement field `u : ℝ² → ℝ²` (components `u i`) that is
`C²` at the point `z`; a homogeneous strain-energy density `W` of the
displacement gradient, Fréchet differentiable at `∇u(z)` with derivative
`K ↦ ∑ᵢⱼ Sᵢⱼ(∇u(z)) Kᵢⱼ` (the stress law `σ = ∂W/∂∇u`, first Piola stress;
for a linear or nonlinear elastic material whose energy depends on the
strain only, this stress is the symmetric Cauchy stress of small strain);
the stress field `y ↦ S(∇u(y))` differentiable at `z`; equilibrium without
body forces at `z`, `∑ⱼ ∂ⱼ σᵢⱼ(z) = 0`.

**Result.** `∑ⱼ ∂ⱼ Pⱼ(z) = 0`, with all partial derivatives Fréchet
derivatives of the genuine two-variable fields.

**What this replaces.** `rice_current_divergence_zero` (EA-38.1) assumes the
elastic chain rule `∂₀W = ∑ σᵢⱼ ∂ⱼ∂₀uᵢ` in already-commuted form, with the
partial derivatives modelled as derivatives of unrelated one-variable
functions. Here the chain rule is derived from the hyperelastic law and the
equality of mixed partials from `C²` regularity (Mathlib's
`ContDiffAt.isSymmSndFDerivAt`).

**Proof sketch.** Differentiate `y ↦ ∂ⱼuᵢ(y)` by applying the second
derivative to `planeBasis j`; compose the energy with the gradient map;
product rule for `σᵢⱼ ∂₀uᵢ`; the terms `σᵢⱼ ∂₀∂ⱼuᵢ` cancel against the chain
rule after swapping the mixed partials, and what remains is
`−∑ᵢ ∂₀uᵢ ∑ⱼ ∂ⱼσᵢⱼ = 0`.

**Not covered.** The contour (J-integral) path independence, which needs the
divergence theorem on the region between two contours (EA-23).

Catalogue: EA-38 (derived strengthening of EA-38.1).
Written by Claude Opus 5.5 medium; not yet built.
-/

namespace Coelestis.Elasticity

open scoped BigOperators

/-- Cartesian basis of the plane: `planeBasis 0 = (1, 0)` is parallel to the crack,
`planeBasis 1 = (0, 1)` is normal to it. -/
def planeBasis : Fin 2 → ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))]

/-- Displacement gradient `Hᵢⱼ(y) = ∂ⱼ uᵢ(y)`, the Fréchet derivative of the
component `uᵢ` applied to the basis vector `planeBasis j`. -/
noncomputable def displacementGradient (u : Fin 2 → ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    Fin 2 → Fin 2 → ℝ :=
  fun i j => fderiv ℝ (u i) y (planeBasis j)

/-- Component `j` of the Rice configurational current of a displacement field
`u` in a homogeneous material with energy density `W` of the displacement
gradient and (Piola) stress law `S`:
`Pⱼ = W(∇u) δ₀ⱼ − ∑ᵢ Sᵢⱼ(∇u) ∂₀uᵢ`. -/
noncomputable def riceCurrentField (W : (Fin 2 → Fin 2 → ℝ) → ℝ)
    (S : (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ × ℝ → ℝ)
    (j : Fin 2) (y : ℝ × ℝ) : ℝ :=
  riceCurrent (W (displacementGradient u y)) (S (displacementGradient u y))
    (fun i => displacementGradient u y i 0) j

/-- Jet form used in the proof: the same identity with the first derivatives
of the gradient and stress fields named, mixed partials symmetric. -/
theorem rice_current_field_divergence_of_jets
    (u : Fin 2 → ℝ × ℝ → ℝ) (W : (Fin 2 → Fin 2 → ℝ) → ℝ)
    (S : (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) (z : ℝ × ℝ)
    (dW : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ)
    (L dS : Fin 2 → Fin 2 → (ℝ × ℝ) →L[ℝ] ℝ)
    (hEnergy : HasFDerivAt W dW (displacementGradient u z))
    (hStress : ∀ K, dW K = ∑ i, ∑ j, S (displacementGradient u z) i j * K i j)
    (hGrad : ∀ i j, HasFDerivAt (fun y => displacementGradient u y i j) (L i j) z)
    (hMixed : ∀ i, L i 1 (planeBasis 0) = L i 0 (planeBasis 1))
    (hStressJet : ∀ i j,
      HasFDerivAt (fun y => S (displacementGradient u y) i j) (dS i j) z)
    (hEquil : ∀ i, dS i 0 (planeBasis 0) + dS i 1 (planeBasis 1) = 0) :
    ∑ j, fderiv ℝ (riceCurrentField W S u j) z (planeBasis j) = 0 := by
  have hH : HasFDerivAt (displacementGradient u)
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => L i j) z :=
    (hasFDerivAt_pi (F' := fun _ : Fin 2 => Fin 2 → ℝ)
      (φ := fun i y j => displacementGradient u y i j)
      (φ' := fun i => ContinuousLinearMap.pi fun j => L i j)).2 fun i =>
        (hasFDerivAt_pi (F' := fun _ : Fin 2 => ℝ)
          (φ := fun j y => displacementGradient u y i j) (φ' := L i)).2 (hGrad i)
  have hWH := hEnergy.comp z hH
  have hfun0 : riceCurrentField W S u 0 = fun y =>
      W (displacementGradient u y) -
        (S (displacementGradient u y) 0 0 * displacementGradient u y 0 0 +
          S (displacementGradient u y) 1 0 * displacementGradient u y 1 0) := by
    funext y
    simp [riceCurrentField, riceCurrent, Fin.sum_univ_two]
  have hfun1 : riceCurrentField W S u 1 = fun y =>
      -(S (displacementGradient u y) 0 1 * displacementGradient u y 0 0 +
          S (displacementGradient u y) 1 1 * displacementGradient u y 1 0) := by
    funext y
    simp [riceCurrentField, riceCurrent, Fin.sum_univ_two]
  have h0 : HasFDerivAt (fun y =>
      W (displacementGradient u y) -
        (S (displacementGradient u y) 0 0 * displacementGradient u y 0 0 +
          S (displacementGradient u y) 1 0 * displacementGradient u y 1 0)) _ z :=
    hWH.fun_sub (((hStressJet 0 0).fun_mul (hGrad 0 0)).fun_add
      ((hStressJet 1 0).fun_mul (hGrad 1 0)))
  have h1 := (((hStressJet 0 1).fun_mul (hGrad 0 0)).fun_add
    ((hStressJet 1 1).fun_mul (hGrad 1 0))).fun_neg
  rw [Fin.sum_univ_two, hfun0, hfun1, h0.fderiv, h1.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, hStress, ContinuousLinearMap.pi_apply,
    Fin.sum_univ_two]
  linear_combination S (displacementGradient u z) 0 1 * hMixed 0 +
    S (displacementGradient u z) 1 1 * hMixed 1 -
    displacementGradient u z 0 0 * hEquil 0 - displacementGradient u z 1 0 * hEquil 1

/-- **Local conservation of the Rice current (genuine fields).** For a `C²`
displacement, a hyperelastic stress law and equilibrium without body forces
at `z`, the divergence of the Rice current vanishes at `z`. -/
theorem rice_current_field_divergence_zero
    (u : Fin 2 → ℝ × ℝ → ℝ) (W : (Fin 2 → Fin 2 → ℝ) → ℝ)
    (S : (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) (z : ℝ × ℝ)
    (dW : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ)
    (hSmooth : ∀ i, ContDiffAt ℝ 2 (u i) z)
    (hEnergy : HasFDerivAt W dW (displacementGradient u z))
    (hStress : ∀ K, dW K = ∑ i, ∑ j, S (displacementGradient u z) i j * K i j)
    (hStressDiff : ∀ i j,
      DifferentiableAt ℝ (fun y => S (displacementGradient u y) i j) z)
    (hEquil : ∀ i,
      ∑ j, fderiv ℝ (fun y => S (displacementGradient u y) i j) z (planeBasis j) = 0) :
    ∑ j, fderiv ℝ (riceCurrentField W S u j) z (planeBasis j) = 0 := by
  have hG : ∀ i, DifferentiableAt ℝ (fderiv ℝ (u i)) z := fun i =>
    ((hSmooth i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hSymm : ∀ i, IsSymmSndFDerivAt ℝ (u i) z := fun i =>
    (hSmooth i).isSymmSndFDerivAt (by simp)
  refine rice_current_field_divergence_of_jets u W S z dW
    (fun i j => (fderiv ℝ (fderiv ℝ (u i)) z).flip (planeBasis j))
    (fun i j => fderiv ℝ (fun y => S (displacementGradient u y) i j) z)
    hEnergy hStress ?_ ?_ (fun i j => (hStressDiff i j).hasFDerivAt) ?_
  · intro i j
    have h := (hG i).hasFDerivAt.clm_apply (hasFDerivAt_const (planeBasis j) z)
    simp only [ContinuousLinearMap.comp_zero, zero_add] at h
    exact h
  · intro i
    simp only [ContinuousLinearMap.flip_apply]
    exact hSymm i (planeBasis 0) (planeBasis 1)
  · intro i
    have hE := hEquil i
    rw [Fin.sum_univ_two] at hE
    exact hE

end Coelestis.Elasticity
