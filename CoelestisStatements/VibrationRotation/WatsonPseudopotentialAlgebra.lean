import CoelestisStatements.VibrationRotation.WatsonSumRules

/-!
# Algebra of Watson's pseudopotential (VR-13)

**Theory.** Watson (1968) reduces the operator-ordering remainder of the vibration-rotation
Hamiltonian to the mass-dependent scalar `U = −(ħ²/8) Σ_a μ_aa`. After the derivatives of
`μ = I''⁻¹ I_e I''⁻¹` and of the Darling–Dennison weight are written through `K = I''⁻¹`, what is
left is matrix algebra plus two geometric facts about complete Eckart normal modes. This file
proves both the geometric facts and the algebra; `VibrationRotation.WatsonPseudopotential` does
the calculus and the final substitution.

**Setting.** As in `VibrationRotation.WatsonSumRules`: point masses `m_α` at the reference
positions `a_α`, mode vectors `c_α k`, with the explicit hypotheses `hCOM`, `hTrans`, `hOrtho`,
`hEckart`, `hSpan`, `hIe : det I_e ≠ 0` and `hM : Σ m ≠ 0`. Notation: `S = Σ m a aᵀ`
(`secondMoment`, so `I_e = tr S − S`), `B_k = ½ a^{(k)} = ∂I''/∂Q_k` (`modeInertia`),
`L = I_e⁻¹`, `ω(K) = axial(I_e K − K I_e)` (`bodyOmega`), and the infinitesimal rotation
`δ_b(Y) = ½([E_b, Y] − [[L Y e_b]×, I_e])` (`rotDir`).

**Derived.**
* `modeInertia_sum_rule`: `Σ_k (B_k)_pq (B_k)_rs` in closed form (`sumRuleTensor`), from
  completeness (`hSpan`) through `modeSum_parseval`.
* `zeta_modeInertia_sum`: `Σ_l ζ^b_kl B_l = δ_b(B_k)`, and `coriolis_modeInertia_sum`:
  `Σ_l (Σ_k ζ^b_kl Q_k) B_l = δ_b(I''(Q) − I_e)`.
* `watson_trace_identity`: for symmetric `K`, `S`, `L` with `L I_e = 1` and `K Nᵀ = L`, the
  rotational and vibrational closed forms add up to `−¼ tr(K I_e K)`; proved by an explicit
  polynomial certificate.
* `trace_rotDir`, `rotDir_sandwich`, `sandwich_quadratic`, `vib_sum` and the combination
  `watson_pseudopotential_pointwise`: the three groups of terms of the ordering potential at
  one configuration add up to `−¼ tr(K I_e K)`.

**Not covered.** Derivatives; see `VibrationRotation.WatsonPseudopotential`. Linear molecules
(`det I_e = 0`) are excluded.

Catalogue id: VR-13. Written by Claude Opus 5.5 medium. Statements; proofs in
`Coelestis/VibrationRotation/WatsonPseudopotentialAlgebra.lean`.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Matrix

/-- The matrix of `p × ·`. -/
def skewMat (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -p 2, p 1; p 2, 0, -p 0; -p 1, p 0, 0]

/-- The axial vector `ω` with `skewMat ω = M − Mᵀ` read off below the diagonal. -/
def axialVec (M : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ := ![M 2 1, M 0 2, M 1 0]

/-- `ω(K) = axial(J K − K J)`. -/
def bodyOmega (J K : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ := axialVec (J * K - K * J)

/-- `Z_b = K δ_b K` after eliminating `X = K⁻¹`; `N = I_e⁻¹ I''`. -/
noncomputable def rotSandwich (J K N : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (K * skewMat (Pi.single b 1) - skewMat (Pi.single b 1) * K) -
    (1 / 2 : ℝ) • (K * (skewMat (N *ᵥ Pi.single b 1) * J - J * skewMat (N *ᵥ Pi.single b 1)) * K)

/-- `ρ(F_pq) = −½ (S e_p × e_q + S e_q × e_p)`. -/
noncomputable def sumRuleRho (S : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3) : Fin 3 → ℝ :=
  (-(1 / 2 : ℝ)) • ((S *ᵥ Pi.single p 1) ⨯₃ Pi.single q 1 + (S *ᵥ Pi.single q 1) ⨯₃ Pi.single p 1)

/-- Closed form of `Σ_k (B_k)_pq (B_k)_rs`. -/
noncomputable def sumRuleTensor (S L : Matrix (Fin 3) (Fin 3) ℝ) (p q r s : Fin 3) : ℝ :=
  (if p = q then 1 else 0) * (if r = s then 1 else 0) * S.trace
    - (if p = q then 1 else 0) * S r s - (if r = s then 1 else 0) * S p q
    + (1 / 4) * (S p r * (if q = s then 1 else 0) + S p s * (if q = r then 1 else 0)
      + S q r * (if p = s then 1 else 0) + S q s * (if p = r then 1 else 0))
    - sumRuleRho S p q ⬝ᵥ (L *ᵥ sumRuleRho S r s)

/-- Vibrational part `Σ_k (v_k² − ∂_k v_k)` in closed form. -/
noncomputable def vibPart (K S L : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ p, ∑ q, ∑ r, ∑ s, ((1 / 4) * K q p * K s r - (1 / 2) * K s p * K q r) *
    sumRuleTensor S L p q r s

/-- Rotational part `Σ μ w w − Σ D_a(μ w)` in closed form. -/
noncomputable def rotPart (J K L N : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 4) * (bodyOmega J K ⬝ᵥ (L *ᵥ bodyOmega J K)) -
    (1 / 2) * ∑ b, ((rotSandwich J K N b *ᵥ bodyOmega J K) b +
      (K *ᵥ bodyOmega J (rotSandwich J K N b)) b)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem watson_trace_identity (K S L N : Matrix (Fin 3) (Fin 3) ℝ)
    (hK : Kᵀ = K) (hS : Sᵀ = S) (hL : Lᵀ = L)
    (hP : K * Nᵀ = L) (hLJ : L * (S.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S) = 1)
    (hJ : (S.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S).det ≠ 0) :
    rotPart (S.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S) K L N + vibPart K S L =
      -(1 / 4) * (K * (S.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S) * K).trace := by
  sorry

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Second moment `S = Σ_α m_α a_α a_αᵀ` of the reference geometry. -/
noncomputable def secondMoment (m : ι → ℝ) (a : ι → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ α, m α • vecMulVec (a α) (a α)

/-- Watson's rotation action `δ_b(Y) = ½([E_b, Y] − [[I_e⁻¹ Y e_b]×, I_e])` on symmetric
matrices (`J = I_e`, `L = I_e⁻¹`). -/
noncomputable def rotDir (J L : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3)
    (Y : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • ((skewMat (Pi.single b 1) * Y - Y * skewMat (Pi.single b 1)) -
    (skewMat (L *ᵥ (Y *ᵥ Pi.single b 1)) * J - J * skewMat (L *ᵥ (Y *ᵥ Pi.single b 1))))

/-- `B_k = ½ a^{(k)} = ∂ I'' / ∂ Q_k`. -/
noncomputable def modeInertia (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (k : κ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • inertiaFirstOrder m a (fun α => c α k)

/-- The displacement field `F_ij` with `⟨d, F_ij⟩ = (½ A(d))_ij`. -/
noncomputable def inertiaField (a : ι → Fin 3 → ℝ) (i j : Fin 3) : ι → Fin 3 → ℝ :=
  fun α => (if i = j then a α else 0) - (1 / 2 : ℝ) • (a α i • Pi.single j 1 + a α j • Pi.single i 1)

theorem skewMat_mulVec (p v : Fin 3 → ℝ) : skewMat p *ᵥ v = p ⨯₃ v := by
  sorry

theorem halfFirstOrder_apply (m : ι → ℝ) (a d : ι → Fin 3 → ℝ) (i j : Fin 3) :
    ((1 / 2 : ℝ) • inertiaFirstOrder m a d) i j = massDot m d (inertiaField a i j) := by
  sorry

theorem massDot_sum_left (m : ι → ℝ) (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ)
    (y : ι → Fin 3 → ℝ) :
    massDot m (bodyVelocity c Q) y = ∑ k, Q k * massDot m (fun α => c α k) y := by
  sorry

theorem watsonHalfInertia_eq_sum (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (Q : κ → ℝ) :
    watsonHalfInertia m a c Q = inertiaTensor m a + ∑ k, Q k • modeInertia m a c k := by
  sorry

theorem inertiaTensor_eq_secondMoment (m : ι → ℝ) (a : ι → Fin 3 → ℝ) :
    inertiaTensor m a = (secondMoment m a).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      secondMoment m a := by
  sorry

theorem sum_inertiaField (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (hCOM : ∑ α, m α • a α = 0)
    (i j : Fin 3) : ∑ α, m α • inertiaField a i j α = 0 := by
  sorry

theorem secondMoment_apply (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (i j : Fin 3) :
    secondMoment m a i j = ∑ α, m α * (a α i * a α j) := by
  sorry

theorem secondMoment_trace (m : ι → ℝ) (a : ι → Fin 3 → ℝ) :
    (secondMoment m a).trace = ∑ α, m α * (a α 0 * a α 0 + a α 1 * a α 1 + a α 2 * a α 2) := by
  sorry

theorem massDot_inertiaField (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (p q r s : Fin 3) :
    massDot m (inertiaField a p q) (inertiaField a r s) =
      (if p = q then 1 else 0) * (if r = s then 1 else 0) * (secondMoment m a).trace
        - (if p = q then 1 else 0) * secondMoment m a r s
        - (if r = s then 1 else 0) * secondMoment m a p q
        + (1 / 4) * (secondMoment m a p r * (if q = s then 1 else 0)
          + secondMoment m a p s * (if q = r then 1 else 0)
          + secondMoment m a q r * (if p = s then 1 else 0)
          + secondMoment m a q s * (if p = r then 1 else 0)) := by
  sorry

theorem rotMoment_inertiaField (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (i j : Fin 3) :
    rotMoment m a (inertiaField a i j) = sumRuleRho (secondMoment m a) i j := by
  sorry

theorem modeInertia_sum_rule [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (p q r s : Fin 3) :
    ∑ k, modeInertia m a c k p q * modeInertia m a c k r s =
      sumRuleTensor (secondMoment m a) (inertiaTensor m a)⁻¹ p q r s := by
  sorry

theorem skewMat_sum_smul (m : ι → ℝ) (w : ι → Fin 3 → ℝ) :
    skewMat (∑ α, m α • w α) = ∑ α, m α • skewMat (w α) := by
  sorry

theorem inertiaFirstOrder_cross (m : ι → ℝ) (a x : ι → Fin 3 → ℝ) (u : Fin 3 → ℝ)
    (hEck : ∑ α, m α • (a α ⨯₃ x α) = 0) :
    inertiaFirstOrder m a (fun α => u ⨯₃ x α) = (1 / 2 : ℝ) •
      (skewMat u * inertiaFirstOrder m a x - inertiaFirstOrder m a x * skewMat u) := by
  sorry

theorem rho_commutator (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) (p : Fin 3 → ℝ)
    (i j : Fin 3) :
    p ⬝ᵥ sumRuleRho S i j = (1 / 2) * (skewMat p * (S.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S) -
      (S.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S) * skewMat p) i j := by
  sorry

theorem secondMoment_transpose (m : ι → ℝ) (a : ι → Fin 3 → ℝ) :
    (secondMoment m a)ᵀ = secondMoment m a := by
  sorry

theorem inertiaTensor_transpose (m : ι → ℝ) (a : ι → Fin 3 → ℝ) :
    (inertiaTensor m a)ᵀ = inertiaTensor m a := by
  sorry

theorem inertiaTensor_inv_transpose (m : ι → ℝ) (a : ι → Fin 3 → ℝ) :
    ((inertiaTensor m a)⁻¹)ᵀ = (inertiaTensor m a)⁻¹ := by
  sorry

/-- **Coriolis action on the inertia derivatives (Watson).** For a complete set of Eckart normal
modes, `Σ_l ζ^b_kl B_l = δ_b(B_k)`: the vibrational angular momentum acts on the first-order
inertia tensors as the infinitesimal rotation `δ_b`. -/
theorem zeta_modeInertia_sum [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (k : κ) (b : Fin 3) :
    ∑ l, coriolisZeta m c k l b • modeInertia m a c l =
      rotDir (inertiaTensor m a) (inertiaTensor m a)⁻¹ b (modeInertia m a c k) := by
  sorry

theorem skewMat_add (p q : Fin 3 → ℝ) : skewMat (p + q) = skewMat p + skewMat q := by
  sorry

theorem skewMat_smul (r : ℝ) (p : Fin 3 → ℝ) : skewMat (r • p) = r • skewMat p := by
  sorry

theorem rotDir_add (J L : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3) (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    rotDir J L b (Y + Z) = rotDir J L b Y + rotDir J L b Z := by
  sorry

theorem rotDir_smul (J L : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3) (r : ℝ)
    (Y : Matrix (Fin 3) (Fin 3) ℝ) : rotDir J L b (r • Y) = r • rotDir J L b Y := by
  sorry

/-- `δ_b` as a linear map. -/
noncomputable def rotDirLM (J L : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun := rotDir J L b
  map_add' := rotDir_add J L b
  map_smul' := rotDir_smul J L b

theorem rotDir_self (J L : Matrix (Fin 3) (Fin 3) ℝ) (hLJ : L * J = 1) (b : Fin 3) :
    rotDir J L b J = 0 := by
  sorry

/-- `Σ_l (Σ_k ζ^b_kl Q_k) B_l = δ_b(I''(Q) − I_e)`. -/
theorem coriolis_modeInertia_sum [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (Q : κ → ℝ) (b : Fin 3) :
    ∑ l, (∑ k, coriolisZeta m c k l b * Q k) • modeInertia m a c l =
      rotDir (inertiaTensor m a) (inertiaTensor m a)⁻¹ b
        (watsonHalfInertia m a c Q - inertiaTensor m a) := by
  sorry

/-- Pure identity behind `w_b`: `−½ tr(K [P, J]) = (N e_b)·ω` for `P = [N e_b]×`. -/
theorem trace_skew_commutator (J K N : Matrix (Fin 3) (Fin 3) ℝ) (hJ : Jᵀ = J) (hK : Kᵀ = K)
    (b : Fin 3) :
    -(1 / 2 : ℝ) * (K * (skewMat (N *ᵥ Pi.single b 1) * J - J * skewMat (N *ᵥ Pi.single b 1))).trace
      = (Nᵀ *ᵥ bodyOmega J K) b := by
  sorry

/-- `tr(K δ_b(X − J)) = (Nᵀ ω)_b` with `N = L X`, for `K = X⁻¹`, `L = J⁻¹`. -/
theorem trace_rotDir (J K L X : Matrix (Fin 3) (Fin 3) ℝ) (hJ : Jᵀ = J) (hK : Kᵀ = K)
    (hKX : K * X = 1) (hXK : X * K = 1) (hLJ : L * J = 1) (b : Fin 3) :
    (K * rotDir J L b (X - J)).trace = ((L * X)ᵀ *ᵥ bodyOmega J K) b := by
  sorry

/-! ### Pointwise algebra of the pseudopotential -/

theorem skewMat_sub (p q : Fin 3 → ℝ) : skewMat (p - q) = skewMat p - skewMat q := by
  sorry

theorem bodyOmega_add (J M N : Matrix (Fin 3) (Fin 3) ℝ) :
    bodyOmega J (M + N) = bodyOmega J M + bodyOmega J N := by
  sorry

theorem bodyOmega_smul (J M : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) :
    bodyOmega J (r • M) = r • bodyOmega J M := by
  sorry

theorem bodyOmega_neg (J M : Matrix (Fin 3) (Fin 3) ℝ) :
    bodyOmega J (-M) = -bodyOmega J M := by
  sorry

/-- `Ψ_i(M) = −½ ((M ω)_i + (K ω(M))_i)`: the change of `−½ (K ω(K))_i` when `K` moves by `M`. -/
noncomputable def omegaVariation (J K : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ((M *ᵥ bodyOmega J K) i + (K *ᵥ bodyOmega J M) i)

theorem omegaVariation_sum (J K : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) (y : κ → ℝ)
    (M : κ → Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ l, y l * omegaVariation J K i (M l) = omegaVariation J K i (∑ l, y l • M l) := by
  sorry

theorem rotDir_sandwich (J K L X : Matrix (Fin 3) (Fin 3) ℝ) (hKX : K * X = 1)
    (hXK : X * K = 1) (hLJ : L * J = 1) (b : Fin 3) :
    K * rotDir J L b (X - J) * K = rotSandwich J K (L * X) b := by
  sorry

theorem sandwich_mulVec (J K L X : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (hX : Xᵀ = X)
    (hL : Lᵀ = L) (hKX : K * X = 1) (hJL : J * L = 1) :
    (K * J * K) *ᵥ ((L * X)ᵀ *ᵥ v) = K *ᵥ v := by
  sorry

theorem sandwich_quadratic (J K L X : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (hX : Xᵀ = X)
    (hL : Lᵀ = L) (hKX : K * X = 1) (hXK : X * K = 1) (hJL : J * L = 1) :
    ∑ i, ∑ j, (K * J * K) i j * (-(1 / 2 : ℝ) * ((L * X)ᵀ *ᵥ v) i) *
        (-(1 / 2 : ℝ) * ((L * X)ᵀ *ᵥ v) j) = (1 / 4) * (v ⬝ᵥ (L *ᵥ v)) := by
  sorry

set_option maxHeartbeats 4000000 in
theorem vib_mode_expand (K B : Matrix (Fin 3) (Fin 3) ℝ) :
    (-(1 / 2 : ℝ) * (K * B).trace) ^ 2 - (1 / 2) * (K * B * K * B).trace =
      ∑ p, ∑ q, ∑ r, ∑ s, ((1 / 4) * K q p * K s r - (1 / 2) * K s p * K q r) *
        (B p q * B r s) := by
  sorry

theorem vib_sum (K S L : Matrix (Fin 3) (Fin 3) ℝ) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (hT : ∀ p q r s, ∑ k, B k p q * B k r s = sumRuleTensor S L p q r s) :
    ∑ k, ((-(1 / 2 : ℝ) * (K * B k).trace) ^ 2 - (1 / 2) * (K * B k * K * B k).trace) =
      vibPart K S L := by
  sorry

/-- **Pointwise pseudopotential identity.** With `K = I''⁻¹`, `L = I_e⁻¹`, the inertia
derivatives `B_k`, the Coriolis action `Σ_l y_il B_l = δ_i(I'' − I_e)` and the tensor sum rule,
the three groups of terms of the ordering potential (with `v_l = −½ tr(K B_l)`,
`w_i = Σ_l y_il v_l`, and the derivatives of `μ w` and `v` written through `−K B_l K`) add up
to `−¼ tr(K I_e K) = −¼ Σ_a μ_aa`. -/
theorem watson_pseudopotential_pointwise (S J K L X : Matrix (Fin 3) (Fin 3) ℝ)
    (B : κ → Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → κ → ℝ)
    (hJS : J = S.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S)
    (hS : Sᵀ = S) (hK : Kᵀ = K) (hX : Xᵀ = X) (hL : Lᵀ = L)
    (hKX : K * X = 1) (hXK : X * K = 1) (hLJ : L * J = 1) (hJL : J * L = 1) (hJ : J.det ≠ 0)
    (hRot : ∀ i, ∑ l, y i l • B l = rotDir J L i (X - J))
    (hT : ∀ p q r s, ∑ k, B k p q * B k r s = sumRuleTensor S L p q r s) :
    ∑ i, ∑ j, (K * J * K) i j * (∑ l, y i l * (-(1 / 2 : ℝ) * (K * B l).trace)) *
        (∑ l, y j l * (-(1 / 2 : ℝ) * (K * B l).trace)) -
      ∑ i, ∑ l, y i l * omegaVariation J K i (-(K * B l * K)) +
      ∑ k, ((-(1 / 2 : ℝ) * (K * B k).trace) ^ 2 - (1 / 2) * (K * B k * K * B k).trace) =
      -(1 / 4) * (K * J * K).trace := by
  sorry

end Coelestis.VibrationRotation
