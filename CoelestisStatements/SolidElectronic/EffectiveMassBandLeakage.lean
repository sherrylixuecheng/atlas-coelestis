import CoelestisStatements.SolidElectronic.EffectiveMassTaylorWindow

/-!
# BS-09 · Complement leakage in the finite microscopic fibre equation

Decompose the exact coupled eigenstate into its component along each
normalized Bloch eigenvector and an orthogonal complement. A lower
singular-value bound at the target energy on that complement controls
its size. Its contribution to the projected envelope equation is then
bounded by a second application of the perturbation. Both estimates are
on the given finite grid; the complement resolvent bound and the Bloch
gauge are inputs.
-/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.SolidElectronic

variable {H K : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complement to the unit band direction. -/
noncomputable def effectiveMassLeakage (u ψ : H) : H := ψ - ⟪u, ψ⟫_ℂ • u

/-- The complement satisfies a gap-controlled estimate, and the projected
one-band equation has a residual bounded by the resulting admixture. -/
theorem effective_mass_finite_leakage
    (p : K → ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ) (u ψ : K → H)
    (hu : ∀ k, ‖u k‖ = 1) (energy g : ℝ) (hg : 0 < g)
    (A : K → H →ₗ[ℂ] H) (hA : ∀ k, (A k).IsSymmetric)
    (hband : ∀ k, A k (u k) = (ε (p k) : ℂ) • u k)
    (hgap : ∀ k (v : H), ⟪u k, v⟫_ℂ = 0 →
      g * ‖v‖ ≤ ‖A k v - (energy : ℂ) • v‖)
    (hEq : ∀ k, A k (ψ k) + ∑ q, V (p k - p q) • ψ q = (energy : ℂ) • ψ k)
    (k : K) :
    let f := fun j => ⟪u j, ψ j⟫_ℂ
    let χ := fun j => effectiveMassLeakage (u j) (ψ j)
    (‖χ k‖ ≤ (∑ q, ‖V (p k - p q)‖ * ‖ψ q‖) / g) ∧
    ‖envelopeAction p ε V (fun j q => ⟪u j, u q⟫_ℂ) f k - (energy : ℂ) * f k‖ ≤
      ∑ q, ‖V (p k - p q)‖ * ((∑ j, ‖V (p q - p j)‖ * ‖ψ j‖) / g) := fun j => ⟪u j, ψ j⟫_ℂ
    let χ := fun j => effectiveMassLeakage (u j) (ψ j)
    (‖χ k‖ ≤ (∑ q, ‖V (p k - p q)‖ * ‖ψ q‖) / g) ∧
    ‖envelopeAction p ε V (fun j q => ⟪u j, u q⟫_ℂ) f k - (energy : ℂ) * f k‖ ≤
      ∑ q, ‖V (p k - p q)‖ * ((∑ j, ‖V (p q - p j)‖ * ‖ψ j‖) / g) := by
  let f := fun j => ⟪u j, ψ j⟫_ℂ
  let χ := fun j => effectiveMassLeakage (u j) (ψ j)
  have hunit (j : K) : ⟪u j, u j⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu]
  have hχ (j : K) : ⟪u j, χ j⟫_ℂ = 0 := by
    change ⟪u j, ψ j - f j • u j⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, hunit, mul_one]
    exact sub_self (f j)
  have hdecomp (j : K) : ψ j = f j • u j + χ j := by
    dsimp [χ, f, effectiveMassLeakage]
    abel
  have hAinner (j : K) (v : H) : ⟪u j, A j v⟫_ℂ = (ε (p j) : ℂ) * ⟪u j, v⟫_ℂ := by
    rw [← hA j (u j) v, hband, inner_smul_left, Complex.conj_ofReal]
  have hLeak (j : K) : ‖χ j‖ ≤ (∑ q, ‖V (p j - p q)‖ * ‖ψ q‖) / g := by
    let R : Submodule ℂ H := ℂ ∙ u j
    let Q := Rᗮ
    let w := ∑ q, V (p j - p q) • ψ q
    let U := A j (χ j) - (energy : ℂ) • χ j
    have hU : U ∈ Q := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      change ⟪u j, A j (χ j) - (energy : ℂ) • χ j⟫_ℂ = 0
      rw [inner_sub_right, inner_smul_right, hAinner, hχ, mul_zero, mul_zero, sub_zero])
    have hQband : Q.starProjection (u j) = 0 :=
      R.starProjection_orthogonal_apply_eq_zero (Submodule.mem_span_singleton_self _)
    have hdecomp' : A j (ψ j) - (energy : ℂ) • ψ j =
        (f j * ((ε (p j) : ℂ) - energy)) • u j + U := by
      rw [hdecomp j]
      simp only [map_add, map_smul, hband, smul_add, smul_smul, mul_sub, sub_smul, U]
      rw [mul_comm (energy : ℂ) (f j)]
      abel
    have he : A j (ψ j) - (energy : ℂ) • ψ j = -w := by
      change A j (ψ j) - (energy : ℂ) • ψ j =
        -(∑ q, V (p j - p q) • ψ q)
      rw [← hEq j]
      abel
    have hproj := congrArg Q.starProjection (hdecomp'.symm.trans he)
    rw [map_add, map_smul, hQband, smul_zero, zero_add,
      Submodule.starProjection_eq_self_iff.mpr hU, map_neg] at hproj
    apply (le_div_iff₀ hg).mpr
    rw [mul_comm]
    calc
      g * ‖χ j‖ ≤ ‖U‖ := hgap j (χ j) (hχ j)
      _ = ‖Q.starProjection w‖ := by rw [hproj, norm_neg]
      _ ≤ ‖w‖ := Q.norm_starProjection_apply_le _
      _ ≤ ∑ q, ‖V (p j - p q)‖ * ‖ψ q‖ := by
        simpa only [norm_smul] using (norm_sum_le Finset.univ (fun q => V (p j - p q) • ψ q))
  have hscalar : envelopeAction p ε V (fun j q => ⟪u j, u q⟫_ℂ) f k -
      (energy : ℂ) * f k = -∑ q, V (p k - p q) * ⟪u k, χ q⟫_ℂ := by
    have h := congrArg (fun v : H => ⟪u k, v⟫_ℂ) (hEq k)
    simp only [inner_add_right, inner_sum, inner_smul_right, hAinner] at h
    change (ε (p k) : ℂ) * f k + ∑ q, V (p k - p q) * ⟪u k, ψ q⟫_ℂ = _ at h
    have he (q : K) : ⟪u k, ψ q⟫_ℂ =
        f q * ⟪u k, u q⟫_ℂ + ⟪u k, χ q⟫_ℂ := by
      rw [hdecomp q, inner_add_right, inner_smul_right]
    simp_rw [he, mul_add, Finset.sum_add_distrib] at h
    unfold envelopeAction
    have hSwap : (∑ q, V (p k - p q) * (f q * ⟪u k, u q⟫_ℂ)) =
        ∑ q, V (p k - p q) * ⟪u k, u q⟫_ℂ * f q := by
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hSwap] at h
    rw [hunit, hχ, mul_one, mul_zero, add_zero] at h
    linear_combination h
  change (‖χ k‖ ≤ _) ∧ ‖envelopeAction p ε V (fun j q => ⟪u j, u q⟫_ℂ) f k -
    (energy : ℂ) * f k‖ ≤ _
  refine ⟨hLeak k, ?_⟩
  rw [hscalar, norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖⟪u k, χ q⟫_ℂ‖ ≤ ‖u k‖ * ‖χ q‖ := norm_inner_le_norm _ _
    _ = ‖χ q‖ := by rw [hu, one_mul]
    _ ≤ _ := hLeak q

/-- The quadratic envelope equation of an exact finite-grid eigenstate has
dispersion, overlap, and gap-controlled complement errors. -/
theorem effective_mass_quadratic_with_leakage
    (p : K → ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ) (u : ℝ → H) (ψ : K → H)
    (hu : ∀ x, ‖u x‖ = 1) {L : NNReal} (hLip : LipschitzWith L u)
    (energy g M : ℝ) (hg : 0 < g)
    (hsmooth : ContDiff ℝ 3 ε) (hstationary : deriv ε 0 = 0)
    (hthird : ∀ k t, t ∈ Set.uIcc (0 : ℝ) (p k) → |iteratedDeriv 3 ε t| ≤ M)
    (A : K → H →ₗ[ℂ] H) (hA : ∀ k, (A k).IsSymmetric)
    (hband : ∀ k, A k (u (p k)) = (ε (p k) : ℂ) • u (p k))
    (hgap : ∀ k (v : H), ⟪u (p k), v⟫_ℂ = 0 →
      g * ‖v‖ ≤ ‖A k v - (energy : ℂ) • v‖)
    (hEq : ∀ k, A k (ψ k) + ∑ q, V (p k - p q) • ψ q = (energy : ℂ) • ψ k)
    (k : K) :
    let f := fun j => ⟪u (p j), ψ j⟫_ℂ
    ‖envelopeAction p (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0)) V
      (fun _ _ => 1) f k - (energy : ℂ) * f k‖ ≤
      (M * |p k| ^ 3 / 6) * ‖f k‖ +
      (∑ q, ‖V (p k - p q)‖ * ((L : ℝ) * |p k - p q|) * ‖f q‖) +
      ∑ q, ‖V (p k - p q)‖ * ((∑ j, ‖V (p q - p j)‖ * ‖ψ j‖) / g) := fun j => ⟪u (p j), ψ j⟫_ℂ
    ‖envelopeAction p (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0)) V
      (fun _ _ => 1) f k - (energy : ℂ) * f k‖ ≤
      (M * |p k| ^ 3 / 6) * ‖f k‖ +
      (∑ q, ‖V (p k - p q)‖ * ((L : ℝ) * |p k - p q|) * ‖f q‖) +
      ∑ q, ‖V (p k - p q)‖ * ((∑ j, ‖V (p q - p j)‖ * ‖ψ j‖) / g) := by
  let f := fun j => ⟪u (p j), ψ j⟫_ℂ
  let Q := envelopeAction p (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0)) V (fun _ _ => 1) f k
  let B := envelopeAction p ε V (fun j q => ⟪u (p j), u (p q)⟫_ℂ) f k
  have hP := (effective_mass_finite_leakage p ε V (fun j => u (p j)) ψ
    (fun j => hu (p j)) energy g hg A hA hband hgap hEq k).2
  have hdecomp : Q - B =
      ((envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0) (p k) - ε (p k) : ℝ) : ℂ) * f k +
        ∑ q, V (p k - p q) * (1 - ⟪u (p k), u (p q)⟫_ℂ) * f q := by
    dsimp only [Q, B, envelopeAction]
    rw [Complex.ofReal_sub, sub_mul, add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  change ‖Q - (energy : ℂ) * f k‖ ≤ _
  rw [show Q - (energy : ℂ) * f k = (Q - B) + (B - (energy : ℂ) * f k) by ring]
  apply (norm_add_le _ _).trans (add_le_add ?_ hP)
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (effective_mass_taylor_cubic ε M (p k)
      hsmooth hstationary (hthird k)) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_one_sub_blochOverlap_le u hu hLip (p k) (p q))
        (norm_nonneg _)) (norm_nonneg _)

end Coelestis.SolidElectronic
