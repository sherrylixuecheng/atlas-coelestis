import Coelestis.ClassicalDynamics.ShadowHamiltonian
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Exact shadow Hamiltonian of velocity Verlet for a quadratic Hamiltonian in `n` dimensions

**Theory.** For a linear force, velocity Verlet conserves a modified ("shadow") quadratic form
exactly, with no remainder, and that form differs from the true energy by an explicit `h²` term.
This extends MD-04 (one degree of freedom, unit mass) to any finite number of coordinates, any
diagonal mass matrix and any symmetric coupling (stiffness) matrix.

**Setting.** Coordinates indexed by a finite type `ι`; diagonal masses `m : ι → ℝ`, written
`M = diag m`; a symmetric stiffness matrix `K` (`K.IsSymm`), force `F(q) = −K q`. True energy
`H(q, p) = pᵀM⁻¹p/2 + qᵀKq/2`. One step of size `h` is the vendored FormalChem
`verletStep m F h` (kick `h/2`, drift `h`, kick `h/2`; positions and momenta at integer times),
the same integrator as MD-04. `M⁻¹v` is `invMass m v = (vᵢ / mᵢ)ᵢ`, exactly the drift of `driftStep`.

**Shadow form.** `H̃(q, p) = H(q, p) − (h²/8) (Kq)ᵀ M⁻¹ (Kq)`
(equivalently `pᵀM⁻¹p/2 + qᵀ(K − (h²/4) K M⁻¹ K) q/2`). It is exact: there are no `h⁴`
or higher terms in this convention.

**Results.**
* `quadShadow_verletStep`, `quadShadow_iterate`: `H̃` is conserved by one step and by `n` steps,
  for every real `h`, every mass vector and every symmetric `K` (no positivity or step-size
  condition is needed for this algebraic identity).
* `quadEnergy_sub_quadShadow`, `shadowCorrection_nonneg`: `H − H̃ = (h²/8)(Kq)ᵀM⁻¹(Kq)`, which is
  `≥ 0` for positive masses.
* `quadEnergy_error_le`: positive masses, `K` positive semidefinite, and the stability condition
  stated as an explicit hypothesis `(h²/4)(Kq)ᵀM⁻¹(Kq) ≤ θ qᵀKq` for all `q`, with `0 ≤ θ < 1`
  (this is `h² λ_max(M^{-1/2} K M^{-1/2}) ≤ 4θ`, i.e. `h ω_max < 2`), give for every `n`
  `|H(zₙ) − H(z₀)| ≤ θ/(1 − θ) · H(z₀)`.
* `quadVerlet_fin_one`, `quadShadow_fin_one`: with one coordinate, unit mass and `K = ω²`, the
  integrator and the shadow form are exactly MD-04's `hoVerlet` and `shadowEnergy`.

**Proof sketch.** Let `r = p − (h/2)Kq` be the half-step momentum and `w = M⁻¹r`, so
`q' = q + h w` and `p' = r − (h/2)Kq'`. Substituting `p = r + (h/2)Kq` gives
`H̃(q, p) = rᵀM⁻¹r/2 + qᵀKq/2 + (h/2) wᵀKq`; substituting `r = p' + (h/2)Kq'` gives
`H̃(q', p') = rᵀM⁻¹r/2 + q'ᵀKq'/2 − (h/2) wᵀKq'`; expanding `q' = q + h w` with `Kᵀ = K` makes the two
equal. The bound uses `H − H̃ = (h²/8)c(q) ≥ 0`, the conservation of `H̃`, and
`(h²/8)c(q) ≤ (θ/2) qᵀKq`.

**Not covered here.** The general backward-error-analysis theorem for nonlinear forces (the modified
Hamiltonian as an asymptotic series, exponentially small remainders over exponentially long times),
non-diagonal mass matrices, the staggered (half-step momentum) convention, other splitting methods,
and the derivation of the stability constant `θ` from the spectrum of `M^{-1/2} K M^{-1/2}`
(it is an explicit hypothesis here).

Catalogue id: MD-04 extension (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open ChemPaperLib.ComputationalChemistry.MolecularDynamics Matrix

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Inverse diagonal mass matrix applied to a vector, `M⁻¹ v = (vᵢ / mᵢ)ᵢ` (the drift velocity of
FormalChem's `driftStep`). -/
def invMass (m : ι → ℝ) (v : ι → ℝ) : ι → ℝ := fun i => v i / m i

/-- Linear restoring force `F(q) = −K q`. -/
def linForce (K : Matrix ι ι ℝ) : (ι → ℝ) → (ι → ℝ) := fun q => -(K *ᵥ q)

/-- One velocity-Verlet step (FormalChem `verletStep`) for masses `m` and the force `−K q`. -/
def quadVerlet (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) : Phase ι → Phase ι :=
  verletStep m (linForce K) h

/-- True energy `H(q, p) = pᵀM⁻¹p/2 + qᵀKq/2`. -/
def quadEnergy (m : ι → ℝ) (K : Matrix ι ι ℝ) (z : Phase ι) : ℝ :=
  (z.2 ⬝ᵥ invMass m z.2) / 2 + (z.1 ⬝ᵥ K *ᵥ z.1) / 2

/-- The quadratic form `(Kq)ᵀ M⁻¹ (Kq)` that carries the `h²` correction. -/
def shadowCorrection (m : ι → ℝ) (K : Matrix ι ι ℝ) (q : ι → ℝ) : ℝ :=
  (K *ᵥ q) ⬝ᵥ invMass m (K *ᵥ q)

/-- Shadow energy `H̃ = H − (h²/8)(Kq)ᵀM⁻¹(Kq)`. -/
def quadShadow (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) (z : Phase ι) : ℝ :=
  quadEnergy m K z - h ^ 2 / 8 * shadowCorrection m K z.1

set_option linter.unusedSectionVars false in
theorem invMass_add_smul (m a b : ι → ℝ) (c : ℝ) :
    invMass m (a + c • b) = invMass m a + c • invMass m b := by
  funext i
  simp only [invMass, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem dotProduct_invMass_symm (m x y : ι → ℝ) :
    x ⬝ᵥ invMass m y = y ⬝ᵥ invMass m x := by
  simp only [dotProduct, invMass]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dotProduct_invMass (m x y : ι → ℝ) :
    x ⬝ᵥ invMass m y = invMass m x ⬝ᵥ y := by
  simp only [dotProduct, invMass]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dotProduct_invMass_self_nonneg (m : ι → ℝ) (hMass : ∀ i, 0 < m i) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ invMass m v := by
  simp only [dotProduct, invMass]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← mul_div_assoc]
  exact div_nonneg (mul_self_nonneg _) (hMass i).le

theorem dotProduct_mulVec_symm (K : Matrix ι ι ℝ) (hSymm : K.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ K *ᵥ y = y ⬝ᵥ K *ᵥ x := by
  rw [dotProduct_mulVec x K y, ← mulVec_transpose K x, hSymm.eq]
  exact dotProduct_comm _ _

theorem kinetic_expand (m a b : ι → ℝ) (c : ℝ) :
    (a + c • b) ⬝ᵥ invMass m (a + c • b) =
      a ⬝ᵥ invMass m a + 2 * c * (a ⬝ᵥ invMass m b) + c ^ 2 * (b ⬝ᵥ invMass m b) := by
  rw [invMass_add_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_invMass_symm m b a]
  ring

theorem potential_expand (K : Matrix ι ι ℝ) (hSymm : K.IsSymm) (a b : ι → ℝ) (c : ℝ) :
    (a + c • b) ⬝ᵥ K *ᵥ (a + c • b) =
      a ⬝ᵥ K *ᵥ a + 2 * c * (a ⬝ᵥ K *ᵥ b) + c ^ 2 * (b ⬝ᵥ K *ᵥ b) := by
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [dotProduct_mulVec_symm K hSymm b a]
  ring

/-- **Explicit step.** With `r = p − (h/2)Kq`: `q' = q + h M⁻¹r`, `p' = r − (h/2)Kq'`. -/
theorem quadVerlet_apply (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) (q p : ι → ℝ) :
    quadVerlet m K h (q, p) =
      (q + h • invMass m (p - (h / 2) • (K *ᵥ q)),
        (p - (h / 2) • (K *ᵥ q)) -
          (h / 2) • (K *ᵥ (q + h • invMass m (p - (h / 2) • (K *ᵥ q))))) := by
  simp only [quadVerlet, verletStep, Function.comp_apply, kickStep, driftStep, linForce,
    smul_neg, ← sub_eq_add_neg]
  rfl

/-- The shadow energy in half-step-momentum variables: `H̃` after the step, written with `r`. -/
theorem quadShadow_halfStep (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) (hSymm : K.IsSymm)
    (q r : ι → ℝ) :
    quadShadow m K h (q + h • invMass m r, r - (h / 2) • (K *ᵥ (q + h • invMass m r))) =
      quadShadow m K h (q, r + (h / 2) • (K *ᵥ q)) := by
  simp only [quadShadow, quadEnergy, shadowCorrection]
  rw [show r - (h / 2) • (K *ᵥ (q + h • invMass m r)) =
      r + (-(h / 2)) • (K *ᵥ (q + h • invMass m r)) by rw [neg_smul, sub_eq_add_neg]]
  rw [kinetic_expand, kinetic_expand, potential_expand K hSymm]
  have e1 : r ⬝ᵥ invMass m (K *ᵥ (q + h • invMass m r)) =
      invMass m r ⬝ᵥ K *ᵥ q + h * (invMass m r ⬝ᵥ K *ᵥ invMass m r) := by
    rw [dotProduct_invMass, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have e2 : r ⬝ᵥ invMass m (K *ᵥ q) = invMass m r ⬝ᵥ K *ᵥ q := dotProduct_invMass m r _
  have e3 : q ⬝ᵥ K *ᵥ invMass m r = invMass m r ⬝ᵥ K *ᵥ q :=
    dotProduct_mulVec_symm K hSymm q _
  rw [e1, e2, e3]
  ring

/-- **Exact conservation, one step.** For symmetric `K`, velocity Verlet conserves `H̃` exactly. -/
theorem quadShadow_verletStep (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) (hSymm : K.IsSymm)
    (z : Phase ι) : quadShadow m K h (quadVerlet m K h z) = quadShadow m K h z := by
  obtain ⟨q, p⟩ := z
  rw [quadVerlet_apply, quadShadow_halfStep m K h hSymm, sub_add_cancel]

/-- **Exact conservation, all times.** After any number `n` of steps, `H̃` is unchanged. -/
theorem quadShadow_iterate (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) (hSymm : K.IsSymm) (n : ℕ)
    (z : Phase ι) : quadShadow m K h ((quadVerlet m K h)^[n] z) = quadShadow m K h z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', quadShadow_verletStep m K h hSymm, ih]

/-- **The explicit `h²` term.** `H − H̃ = (h²/8)(Kq)ᵀM⁻¹(Kq)`. -/
theorem quadEnergy_sub_quadShadow (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) (z : Phase ι) :
    quadEnergy m K z - quadShadow m K h z = h ^ 2 / 8 * shadowCorrection m K z.1 := by
  unfold quadShadow
  ring

/-- For positive masses the correction form is nonnegative, so `H̃ ≤ H`. -/
theorem shadowCorrection_nonneg (m : ι → ℝ) (K : Matrix ι ι ℝ) (hMass : ∀ i, 0 < m i)
    (q : ι → ℝ) : 0 ≤ shadowCorrection m K q :=
  dotProduct_invMass_self_nonneg m hMass _

/-- **Bounded energy error for all times.** Positive masses, positive semidefinite symmetric `K`,
and the stability condition `(h²/4)(Kq)ᵀM⁻¹(Kq) ≤ θ qᵀKq` with `0 ≤ θ < 1` give, for every `n`,
`|H(zₙ) − H(z₀)| ≤ θ/(1 − θ) · H(z₀)`. -/
theorem quadEnergy_error_le (m : ι → ℝ) (K : Matrix ι ι ℝ) (h θ : ℝ) (hMass : ∀ i, 0 < m i)
    (hSymm : K.IsSymm) (hPSD : ∀ q : ι → ℝ, 0 ≤ q ⬝ᵥ K *ᵥ q) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hStab : ∀ q : ι → ℝ, h ^ 2 / 4 * shadowCorrection m K q ≤ θ * (q ⬝ᵥ K *ᵥ q))
    (n : ℕ) (z : Phase ι) :
    |quadEnergy m K ((quadVerlet m K h)^[n] z) - quadEnergy m K z| ≤
      θ / (1 - θ) * quadEnergy m K z := by
  have hcons := quadShadow_iterate m K h hSymm n z
  generalize (quadVerlet m K h)^[n] z = zn at hcons ⊢
  unfold quadShadow at hcons
  have hEn : quadEnergy m K zn = (zn.2 ⬝ᵥ invMass m zn.2) / 2 + (zn.1 ⬝ᵥ K *ᵥ zn.1) / 2 := rfl
  have hE0 : quadEnergy m K z = (z.2 ⬝ᵥ invMass m z.2) / 2 + (z.1 ⬝ᵥ K *ᵥ z.1) / 2 := rfl
  have hTn := dotProduct_invMass_self_nonneg m hMass zn.2
  have hT0 := dotProduct_invMass_self_nonneg m hMass z.2
  have hV0 := hPSD z.1
  have hcn := shadowCorrection_nonneg m K hMass zn.1
  have hc0 := shadowCorrection_nonneg m K hMass z.1
  have hSn := hStab zn.1
  have hS0 := hStab z.1
  have hh : 0 ≤ h ^ 2 := sq_nonneg h
  have h1 : 0 < 1 - θ := by linarith
  have ha0 : 0 ≤ h ^ 2 / 8 * shadowCorrection m K zn.1 := by positivity
  have hb0 : 0 ≤ h ^ 2 / 8 * shadowCorrection m K z.1 := by positivity
  have ha : h ^ 2 / 8 * shadowCorrection m K zn.1 ≤ θ * (zn.1 ⬝ᵥ K *ᵥ zn.1) / 2 := by linarith
  have hb : h ^ 2 / 8 * shadowCorrection m K z.1 ≤ θ * (z.1 ⬝ᵥ K *ᵥ z.1) / 2 := by linarith
  have hVn : (1 - θ) * ((zn.1 ⬝ᵥ K *ᵥ zn.1) / 2) ≤ quadEnergy m K z := by linarith
  have hB : θ / (1 - θ) * quadEnergy m K z * (1 - θ) = θ * quadEnergy m K z := by
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ h1.ne']
  have hθT0 : 0 ≤ θ * (z.2 ⬝ᵥ invMass m z.2) := mul_nonneg hθ0 hT0
  have hθb : 0 ≤ θ * (h ^ 2 / 8 * shadowCorrection m K z.1) := mul_nonneg hθ0 hb0
  have hX : quadEnergy m K zn - quadEnergy m K z =
      h ^ 2 / 8 * shadowCorrection m K zn.1 - h ^ 2 / 8 * shadowCorrection m K z.1 := by
    linarith
  have hup : quadEnergy m K zn - quadEnergy m K z ≤ θ / (1 - θ) * quadEnergy m K z := by
    rw [hX]
    refine le_of_mul_le_mul_right ?_ h1
    rw [hB]
    nlinarith [mul_le_mul_of_nonneg_right ha h1.le, mul_le_mul_of_nonneg_left hVn hθ0,
      mul_nonneg hb0 h1.le]
  have hlow : h ^ 2 / 8 * shadowCorrection m K z.1 ≤ θ / (1 - θ) * quadEnergy m K z := by
    refine le_of_mul_le_mul_right ?_ h1
    rw [hB]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- **MD-04 is the one-coordinate case: the step.** With unit mass and `K = ω²`, `quadVerlet` is
MD-04's `hoVerlet`. -/
theorem quadVerlet_fin_one (freq h : ℝ) :
    quadVerlet (fun _ => 1) (freq ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) h = hoVerlet freq h := by
  unfold quadVerlet hoVerlet
  congr 1
  funext q
  simp only [linForce, hoForce, smul_mulVec, one_mulVec, neg_smul]

/-- **MD-04 is the one-coordinate case: the shadow form.** With unit mass and `K = ω²`,
`quadShadow` is MD-04's `shadowEnergy`. -/
theorem quadShadow_fin_one (freq h : ℝ) (z : Phase (Fin 1)) :
    quadShadow (fun _ => 1) (freq ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) h z =
      shadowEnergy freq h z := by
  simp only [quadShadow, quadEnergy, shadowCorrection, shadowEnergy, invMass, dotProduct,
    smul_mulVec, one_mulVec, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, div_one]
  ring

end

end Coelestis.ClassicalDynamics
