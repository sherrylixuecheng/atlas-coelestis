import LandauDamping.Book.Independent.Weights

/-!
# Independent physical and Fourier vocabulary

Mathlib-only primitives shared by the independent theorem statement, source datum, and physical
uniqueness class.  This module fixes the characters, synthesis identities, periodicity and mass
conditions, classical Vlasov predicate, transport profile, and vector field norm.
-/

namespace LandauDamping

namespace IndepMV

open MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ## The two characters -/

/-- `e^{i k·x}`, the character of the `2π`-periodic box `𝕋^d = (ℝ/2πℤ)^d` at the frequency
`k ∈ ℤ^d`. **Exponent `i k·x`, not `2πi k·x`** — see the `Weights.lean` docstring. -/
noncomputable def posChar (k : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))

/-- `e^{i⟪η,v⟫}`, the velocity character. **Exponent `i⟪η,v⟫`, not `2πi⟪η,v⟫`**; this is *not*
Mathlib's `𝓕`-frequency, and the relation `η = 2π·w` is proved in the comparator. -/
noncomputable def velChar (eta v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))

@[simp] theorem norm_posChar (k : Fin d → ℤ) (x : Fin d → ℝ) : ‖posChar k x‖ = 1 := by
  rw [posChar, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem norm_velChar (eta v : EuclideanSpace ℝ (Fin d)) : ‖velChar eta v‖ = 1 := by
  rw [velChar, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-! ## The synthesis identities -/

/-- `g` synthesises `u` on `ℝ^d`:  `u(v) = (2π)^{-d}∫_{ℝ^d} g(η) e^{i⟪η,v⟫} dη`. -/
def IsVelSynthesis (g u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin d),
    u v = ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ eta : EuclideanSpace ℝ (Fin d), g eta * velChar eta v

/-- `a` synthesises `u` on `𝕋^d × ℝ^d`:

    u(x,v) = ∑_{k ∈ ℤ^d} [ (2π)^{-d} ∫_{ℝ^d} a(k,η) e^{i⟪η,v⟫} dη ] e^{i k·x} . -/
def IsMixedSynthesis (a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ (x : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)),
    u x v = ∑' k : Fin d → ℤ,
      (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ eta : EuclideanSpace ℝ (Fin d), a k eta * velChar eta v) * posChar k x

/-- `c` synthesises `u` on `𝕋^d`:  `u(x) = ∑_{k ∈ ℤ^d} c(k) e^{i k·x}`. -/
def IsTorusSynthesis (c : (Fin d → ℤ) → ℂ) (u : (Fin d → ℝ) → ℂ) : Prop :=
  ∀ x : Fin d → ℝ, u x = ∑' k : Fin d → ℤ, c k * posChar k x

/-- `a` is the **velocity-moment coefficient family** of `u`: for every multi-index `α`, `a α`
synthesises `v^α·u`. This is what `thm:MV`'s `‖e^{λ⟨∇⟩^s}(v^α u)‖` is a norm of. -/
def IsMomentSynthesis (a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ α : Fin d → ℕ, IsMixedSynthesis (a α) fun x v => ((velMonomial α v : ℝ) : ℂ) * u x v

/-- The velocity-only version, for the equilibrium `f^0`. -/
def IsVelMomentSynthesis (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ α : Fin d → ℕ, IsVelSynthesis (g α) fun v => ((velMonomial α v : ℝ) : ℂ) * u v

/-! ## The box and the mean-zero condition -/

/-- `u` lives on `𝕋^d = (ℝ/2πℤ)^d`: it is `2π`-periodic in each position coordinate. -/
def Periodic2Pi (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ (i : Fin d) (x : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)),
    u (Function.update x i (x i + 2 * Real.pi)) v = u x v

/-- **Locked decision 5**: `∫_{𝕋^d × ℝ^d} h_{in}(x,v) dx dv = 0` — zero total perturbation mass,
*not* vanishing of the whole spatial zero mode. The box integral is over one fundamental domain
`(0, 2π]^d`. -/
def HasZeroTotalMass (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∫ v : EuclideanSpace ℝ (Fin d),
      ∫ x in Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi), u x v) = 0

/-! ## The classical solution

`cleanLD.tex`'s definition, written out in Mathlib primitives. -/

/-- **`cleanLD.tex`'s classical solution of the Vlasov equation associated to `W`.**

Three clauses, all displayed:

1. `ρ̂(t,·)` are the Fourier coefficients of the velocity integral `ρ_F(t,x) = ∫ F(t,x,v) dv`;
2. the field is `E_F = ∇W ∗ (ρ_F − n₀)`, coefficientwise `Ê_j(t,k) = i k_j Ŵ(k) ρ̂(t,k)` — the
   constant background `n₀` contributes only at `k = 0`, where the factor `k_j` annihilates it,
   which is why no `n₀` occurs as a term;
3. at every `(t,x,v)` with `t > 0`, `F` is Fréchet differentiable and

       ∂_t F + v·∇_x F + E_F·∇_v F = 0 ,

   written coordinate-free as `L(1,v,0) + ∑_j E_j·L(0,0,e_j) = 0` for the derivative `L`. By
   linearity of `L`, `L(1,v,0)` **is** `∂_tF + v·∇_xF`, and `L(0,0,e_j)` is `∂_{v_j}F`. Stating it
   at an arbitrary `L` with `HasFDerivAt` as a conjunct — rather than at a chosen derivative —
   means the clause does not depend on how the derivative is spelled, and it asserts
   differentiability rather than presupposing it. -/
def IsClassicalVlasovSolution (W : (Fin d → ℤ) → ℂ)
    (F : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (rhoHat : ℝ → (Fin d → ℤ) → ℂ)
    (Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ) : Prop :=
  (∀ t : ℝ, IsTorusSynthesis (rhoHat t) fun x => ∫ v : EuclideanSpace ℝ (Fin d), F t x v)
    ∧ (∀ (t : ℝ) (k : Fin d → ℤ) (j : Fin d),
        Ehat t k j = Complex.I * ((k j : ℝ) : ℂ) * W k * rhoHat t k)
    ∧ ∀ t : ℝ, 0 < t → ∀ (x : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)),
        ∃ L : (ℝ × (Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
          HasFDerivAt (fun q : ℝ × (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
              L (t, x, v)
            ∧ L ((1 : ℝ), (fun i => v i : Fin d → ℝ), (0 : EuclideanSpace ℝ (Fin d)))
                + ∑ j : Fin d,
                    (∑' k : Fin d → ℤ, Ehat t k j * posChar k x)
                      * L ((0 : ℝ), (0 : Fin d → ℝ), EuclideanSpace.single j (1 : ℝ)) = 0

/-! ## The free-transport profile -/

/-- `g(t,z,v) := h(t, z + tv, v)` with `h(t,x,v) := F(t,x,v) − f^0(v)` — `thm:MV`'s profile,
written as one formula. -/
noncomputable def transportProfile
    (F : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (f0 : EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (z : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  F t (fun i => z i + t * v i) v - f0 v

/-! ## The two weighted conclusion norms

`fieldGevNorm` of `Weights.lean` is scalar; the field is `ℝ^d`-valued, so its `L²_x` norm sums the
components. -/

/-- `‖e^{λ⟨∇_x,t∇_x⟩^s} E(t)‖_{L²(𝕋^d;ℂ^d)}`, on the field's Fourier coefficients. -/
noncomputable def fieldGevNormVec (lam s t : ℝ) (E : (Fin d → ℤ) → Fin d → ℂ) : ℝ :=
  Real.sqrt (∑' k : Fin d → ℤ,
    ∑ j : Fin d, (gevWeight lam s k (t • freqVec k) * ‖E k j‖) ^ 2)

theorem fieldGevNormVec_nonneg (lam s t : ℝ) (E : (Fin d → ℤ) → Fin d → ℂ) :
    0 ≤ fieldGevNormVec lam s t E := Real.sqrt_nonneg _

end IndepMV

end LandauDamping
