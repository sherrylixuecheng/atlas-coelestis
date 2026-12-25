import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Watson's quantum ordering: Darling–Dennison to Watson form (VR-13)

**Theory.** The quantum vibration-rotation Hamiltonian of a nonlinear molecule in the Eckart frame
in Darling–Dennison (Podolsky) form is
`H_DD = ½ μ^{1/4} Σ_ab (J_a − π_a) μ_ab μ^{−1/2} (J_b − π_b) μ^{1/4}
      + ½ μ^{1/4} Σ_k P_k μ^{−1/2} P_k μ^{1/4} + V`,
with `μ = det μ_ab`. Watson (1968) showed that commuting the determinant factors through the
momenta gives `½ Σ (J_a − π_a) μ_ab (J_b − π_b) + ½ Σ P_k² + U + V`, a scalar `U` that he then
evaluated with sum rules to `−(ħ²/8) Σ_a μ_aa`. This file proves the **ordering step** with `U`
computed explicitly; the final evaluation of `U` is not covered.

**Setting.** `A` is any associative ℂ-algebra of operators; `F` is a commutative ℂ-algebra of
functions of the normal coordinates, embedded in `A` by an algebra map `φ`. Model inputs as
explicit hypotheses or data:
* `hJ`: the body-frame angular momenta `J_a` commute with every function of `Q`;
* `hP`: `[P_k, f] = −iħ ∂_k f` for every function `f`, with `∂_k = dQ k` (this contains
  `[Q_l, P_k] = iħ δ_kl` when `dQ k (q l) = δ_kl`);
* `π_a = Σ_kl ζ^a_kl Q_k P_l` (`quantumVibAngMom`) with complex constants `ζ`;
* `μ_ab` is a symmetric matrix of functions, `s` is any invertible function with inverse `sinv`
  (in the Darling–Dennison form `s = μ^{1/4}`, so `s⁻² = μ^{−1/2}`).
The angular-momentum commutators `[J_a, J_b]` and the nature of `s` are not needed.

**Derived.**
* `vibAngMom_commutator`: `[J_a − π_a, f] = iħ D_a f` with `D_a = Σ_kl ζ^a_kl Q_k ∂_l`.
* `darlingDennison_eq_watsonOrdered`: `H_DD = ½ Σ (J_a − π_a) μ_ab (J_b − π_b) + ½ Σ P_k² + U + V`,
  with `U = (ħ²/2)[Σ_ab μ_ab w_a w_b − Σ_ab D_a(μ_ab w_b) + Σ_k (v_k² − ∂_k v_k)]`,
  `w_a = s⁻¹ D_a s`, `v_k = s⁻¹ ∂_k s` (`orderingPotential`). The first-order terms cancel by the
  symmetry of `μ`.

**Not covered.** Watson's evaluation `U = −(ħ²/8) Σ_a μ_aa`, which needs `s = (det μ)^{1/4}`,
`μ = I'⁻¹` from the geometry, Watson's factorisation `I' = I'' I_e⁻¹ I''` (proved in
`VibrationRotation.WatsonClassicalHamiltonian`), and the sum rules relating the first-order
inertia derivatives `a^{(k)}` and the Coriolis constants `ζ`; the derivation of the
Darling–Dennison form from the Cartesian Laplacian; and domains of unbounded operators (the
statement is purely algebraic).

Catalogue id: VR-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Finset

variable {F A κ : Type*} [CommRing F] [Algebra ℂ F] [Ring A] [Algebra ℂ A] [Fintype κ]

private lemma reorder_core (S X Y M dX dY : A) (c : ℂ)
    (hY : Y * S = S * Y + c • dY) (hX : S * X = X * S - c • dX) :
    S * X * M * Y * S =
      X * (S * M * S) * Y + c • (X * (S * M * dY)) - c • ((dX * M * S) * Y) -
        (c * c) • (dX * M * dY) := by
  have hAssoc : S * X * M * Y * S = (S * X) * M * (Y * S) := by simp only [mul_assoc]
  rw [hAssoc, hX, hY]
  simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
  module

/-- Quantum vibrational angular momentum `π_a = Σ_kl ζ^a_kl Q_k P_l`. -/
noncomputable def quantumVibAngMom (φ : F →ₐ[ℂ] A) (ζ : Fin 3 → κ → κ → ℂ) (q : κ → F)
    (P : κ → A) (a : Fin 3) : A :=
  ∑ k, ∑ l, ζ a k l • (φ (q k) * P l)

/-- The first-order operator `D_a f = Σ_kl ζ^a_kl Q_k ∂_l f`. -/
noncomputable def coriolisDerivation (ζ : Fin 3 → κ → κ → ℂ) (q : κ → F) (dQ : κ → F → F)
    (a : Fin 3) (f : F) : F :=
  ∑ k, ∑ l, ζ a k l • (q k * dQ l f)

/-- `[J_a − π_a, f] = iħ D_a f`: the commutator of `J_a − π_a` with a function of `Q`. -/
theorem vibAngMom_commutator (φ : F →ₐ[ℂ] A) (ħ : ℝ) (J : Fin 3 → A) (P : κ → A) (q : κ → F)
    (ζ : Fin 3 → κ → κ → ℂ) (dQ : κ → F → F)
    (hJ : ∀ a f, J a * φ f = φ f * J a)
    (hP : ∀ k f, P k * φ f - φ f * P k = (-(Complex.I * ħ)) • φ (dQ k f)) (a : Fin 3) (f : F) :
    (J a - quantumVibAngMom φ ζ q P a) * φ f =
      φ f * (J a - quantumVibAngMom φ ζ q P a) +
        (Complex.I * ħ) • φ (coriolisDerivation ζ q dQ a f) := by
  have hP' : ∀ k, P k * φ f = φ f * P k + (-(Complex.I * ħ)) • φ (dQ k f) := fun k => by
    rw [← hP k f]; abel
  have hComm : ∀ k, φ (q k) * φ f = φ f * φ (q k) := fun k => by
    rw [← map_mul, ← map_mul, mul_comm]
  have hπ : quantumVibAngMom φ ζ q P a * φ f =
      φ f * quantumVibAngMom φ ζ q P a +
        (-(Complex.I * ħ)) • φ (coriolisDerivation ζ q dQ a f) := by
    simp only [quantumVibAngMom, coriolisDerivation, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, map_sum, map_smul, map_mul, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, hP' l, mul_add, ← mul_assoc, hComm k, mul_assoc, mul_smul_comm, smul_add,
      smul_comm (ζ a k l)]
  rw [sub_mul, hJ, hπ, mul_sub]
  module

/-- The scalar left over when the Darling–Dennison factors `μ^{1/4}`, `μ^{-1/2}` are commuted
through the momenta: with `w_a = s⁻¹ D_a s` and `v_k = s⁻¹ ∂_k s`,
`U = (ħ²/2) [Σ_ab μ_ab w_a w_b − Σ_ab D_a(μ_ab w_b) + Σ_k (v_k² − ∂_k v_k)]`. -/
noncomputable def orderingPotential (ħ : ℝ) (ζ : Fin 3 → κ → κ → ℂ) (q : κ → F)
    (dQ : κ → F → F) (μ : Fin 3 → Fin 3 → F) (s sinv : F) : F :=
  ((ħ : ℂ) ^ 2 / 2) •
    (∑ a, ∑ b, μ a b * (sinv * coriolisDerivation ζ q dQ a s) *
        (sinv * coriolisDerivation ζ q dQ b s) -
      ∑ a, ∑ b, coriolisDerivation ζ q dQ a (μ a b * (sinv * coriolisDerivation ζ q dQ b s)) +
      ∑ k, ((sinv * dQ k s) ^ 2 - dQ k (sinv * dQ k s)))

private lemma darlingDennison_core (φ : F →ₐ[ℂ] A) (ħ : ℝ) (Pi : Fin 3 → A) (P : κ → A)
    (D : Fin 3 → F → F) (dQ : κ → F → F) (μ : Fin 3 → Fin 3 → F) (s sinv : F)
    (hRot : ∀ a f, Pi a * φ f = φ f * Pi a + (Complex.I * ħ) • φ (D a f))
    (hP : ∀ k f, P k * φ f - φ f * P k = (-(Complex.I * ħ)) • φ (dQ k f))
    (hSymm : ∀ a b, μ a b = μ b a) (hInv : s * sinv = 1) :
    (1 / 2 : ℂ) • ∑ a, ∑ b, φ s * Pi a * φ (μ a b * sinv ^ 2) * Pi b * φ s +
      (1 / 2 : ℂ) • ∑ k, φ s * P k * φ (sinv ^ 2) * P k * φ s =
    (1 / 2 : ℂ) • ∑ a, ∑ b, Pi a * φ (μ a b) * Pi b + (1 / 2 : ℂ) • ∑ k, P k * P k +
      φ (((ħ : ℂ) ^ 2 / 2) •
        (∑ a, ∑ b, μ a b * (sinv * D a s) * (sinv * D b s) -
          ∑ a, ∑ b, D a (μ a b * (sinv * D b s)) +
          ∑ k, ((sinv * dQ k s) ^ 2 - dQ k (sinv * dQ k s)))) := by
  set c : ℂ := Complex.I * ħ with hc
  have hVib : ∀ k f, P k * φ f = φ f * P k + (-c) • φ (dQ k f) := fun k f => by
    rw [← hP k f]; abel
  have hcc : c * c = -((ħ : ℂ) ^ 2) := by
    rw [hc]; ring_nf; rw [Complex.I_sq]; ring
  -- rotational terms
  have hRotTerm : ∀ a b, φ s * Pi a * φ (μ a b * sinv ^ 2) * Pi b * φ s =
      Pi a * φ (μ a b) * Pi b + c • (φ (μ a b * (sinv * D b s)) * Pi a) -
        c • (φ (μ a b * (sinv * D a s)) * Pi b) +
        (c * c) • φ (D a (μ a b * (sinv * D b s))) -
        (c * c) • φ (μ a b * (sinv * D a s) * (sinv * D b s)) := by
    intro a b
    rw [reorder_core (φ s) (Pi a) (Pi b) (φ (μ a b * sinv ^ 2)) (φ (D a s)) (φ (D b s)) c
      (by rw [hRot]) (by rw [hRot]; abel)]
    simp only [← map_mul]
    have e1 : s * (μ a b * sinv ^ 2) * s = μ a b := by
      linear_combination (μ a b * (s * sinv + 1)) * hInv
    have e2 : s * (μ a b * sinv ^ 2) * D b s = μ a b * (sinv * D b s) := by
      linear_combination (μ a b * sinv * D b s) * hInv
    have e3 : D a s * (μ a b * sinv ^ 2) * s = μ a b * (sinv * D a s) := by
      linear_combination (μ a b * sinv * D a s) * hInv
    have e4 : D a s * (μ a b * sinv ^ 2) * D b s = μ a b * (sinv * D a s) * (sinv * D b s) := by
      ring
    rw [e1, e2, e3, e4, hRot a (μ a b * (sinv * D b s))]
    module
  -- vibrational terms
  have hVibTerm : ∀ k, φ s * P k * φ (sinv ^ 2) * P k * φ s =
      P k * P k + (c * c) • φ (dQ k (sinv * dQ k s)) - (c * c) • φ ((sinv * dQ k s) ^ 2) := by
    intro k
    rw [reorder_core (φ s) (P k) (P k) (φ (sinv ^ 2)) (φ (dQ k s)) (φ (dQ k s)) (-c)
      (by rw [hVib]) (by rw [hVib]; module)]
    simp only [← map_mul]
    have e1 : s * sinv ^ 2 * s = 1 := by linear_combination (s * sinv + 1) * hInv
    have e2 : s * sinv ^ 2 * dQ k s = sinv * dQ k s := by
      linear_combination (sinv * dQ k s) * hInv
    have e3 : dQ k s * sinv ^ 2 * s = sinv * dQ k s := by
      linear_combination (sinv * dQ k s) * hInv
    have e4 : dQ k s * sinv ^ 2 * dQ k s = (sinv * dQ k s) ^ 2 := by ring
    rw [e1, e2, e3, e4, map_one, mul_one, hVib k (sinv * dQ k s)]
    module
  have hCancel : ∑ a, ∑ b, φ (μ a b * (sinv * D a s)) * Pi b =
      ∑ a, ∑ b, φ (μ a b * (sinv * D b s)) * Pi a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hSymm]
  simp only [hRotTerm, hVibTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    map_smul, map_add, map_sub, map_sum, hcc]
  simp only [← Finset.smul_sum]
  rw [hCancel]
  module

/-- **Darling–Dennison to Watson ordering.** In a ℂ-algebra `A` acting on functions of the normal
coordinates (the commutative algebra `F`, embedded by `φ`), with `J_a` commuting with functions,
`[P_k, f] = −iħ ∂_k f`, the vibrational angular momentum `π_a = Σ ζ^a_kl Q_k P_l`, a symmetric
matrix of functions `μ`, and any invertible function `s` (in Darling–Dennison's form
`s = μ^{1/4}` with `μ` the determinant), the symmetrised kinetic operator
`½ Σ s (J_a − π_a) μ_ab s⁻² (J_b − π_b) s + ½ Σ s P_k s⁻² P_k s + V` equals Watson's ordered form
`½ Σ (J_a − π_a) μ_ab (J_b − π_b) + ½ Σ P_k² + V` plus the scalar `orderingPotential`. -/
theorem darlingDennison_eq_watsonOrdered (φ : F →ₐ[ℂ] A) (ħ : ℝ) (J : Fin 3 → A) (P : κ → A)
    (q : κ → F) (ζ : Fin 3 → κ → κ → ℂ) (dQ : κ → F → F) (μ : Fin 3 → Fin 3 → F)
    (s sinv V : F)
    (hJ : ∀ a f, J a * φ f = φ f * J a)
    (hP : ∀ k f, P k * φ f - φ f * P k = (-(Complex.I * ħ)) • φ (dQ k f))
    (hSymm : ∀ a b, μ a b = μ b a) (hInv : s * sinv = 1) :
    (1 / 2 : ℂ) • ∑ a, ∑ b, φ s * (J a - quantumVibAngMom φ ζ q P a) * φ (μ a b * sinv ^ 2) *
        (J b - quantumVibAngMom φ ζ q P b) * φ s +
      (1 / 2 : ℂ) • ∑ k, φ s * P k * φ (sinv ^ 2) * P k * φ s + φ V =
    (1 / 2 : ℂ) • ∑ a, ∑ b, (J a - quantumVibAngMom φ ζ q P a) * φ (μ a b) *
        (J b - quantumVibAngMom φ ζ q P b) +
      (1 / 2 : ℂ) • ∑ k, P k * P k + φ (orderingPotential ħ ζ q dQ μ s sinv) + φ V := by
  rw [darlingDennison_core φ ħ (fun a => J a - quantumVibAngMom φ ζ q P a) P
    (coriolisDerivation ζ q dQ) dQ μ s sinv (vibAngMom_commutator φ ħ J P q ζ dQ hJ hP) hP hSymm
    hInv, orderingPotential]

end Coelestis.VibrationRotation

