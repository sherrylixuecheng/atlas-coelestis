import Coelestis.ParticlePhysics.PartonImpulseScalingParent
import Coelestis.ParticlePhysics.PartonDiracRepresentation
import Mathlib.Analysis.Matrix.Spectrum

/-!
# PP-22.7–9 · Massless spin completeness for the tagged impulse model

The two free massless spin states are obtained by diagonalizing the
positive-energy projector in the Physlib chiral representation. Their
normalization is twice the positive energy. The resulting physical
vector-current spin product supplies the on-shell input for the
tagged spectator shell limit. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Fermion.Dirac Filter MeasureTheory
open scoped Lorentz.Vector minkowskiMatrix Topology Matrix

namespace Coelestis.ParticlePhysics

/-- A normalized pair of massless one-particle spinors in the Physlib chiral
basis. Columns solve the free Dirac equation and have squared norm
`2p^0`. Their Dirac outer products resolve the slash matrix. -/
noncomputable def PartonMasslessSpinPair (p : Lorentz.Vector)
    (U : Matrix (Fin 4) (Fin 2) ℂ) : Prop :=
  let S := LinearMap.toMatrix chiralBasis chiralBasis (gammaMatrix p)
  let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
  S * U = 0 ∧ Uᴴ * U = (2 * (p (Sum.inl 0) : ℂ)) • 1 ∧ U * Uᴴ * G = S

/-- The vector-current matrix element with initial spin `s` and final
spin `t`, with the Dirac adjoint of the outgoing one-particle state. -/
noncomputable def partonMasslessCurrent (U V : Matrix (Fin 4) (Fin 2) ℂ)
    (μ : Fin 1 ⊕ Fin 3) (s t : Fin 2) : ℂ :=
  let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
  let A := LinearMap.toMatrix chiralBasis chiralBasis (gamma μ)
  (Vᴴ * G * A * U) t s

private noncomputable abbrev γp (μ : Fin 1 ⊕ Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix chiralBasis chiralBasis (gamma μ)

private noncomputable abbrev γtime := γp (Sum.inl 0)

private theorem γtime_sq : γtime * γtime = 1 := by
  rw [← LinearMap.toMatrix_mul, gamma_inl_zero_mul_self, LinearMap.toMatrix_one]

private theorem γtime_adjoint : γtimeᴴ = γtime := by
  change (LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0)))ᴴ = _
  simp only [γtime, γp, gamma_toMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.conjTranspose_apply, Matrix.cons_val_two, Matrix.cons_val_three]

set_option maxHeartbeats 1000000 in
private theorem γtime_mul_γp_adjoint (μ : Fin 1 ⊕ Fin 3) :
    (γtime * γp μ)ᴴ = γtime * γp μ := by
  simp only [γtime, γp, gamma_toMatrix]
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]

private theorem partonSlash_right_γtime_Hermitian (p : Lorentz.Vector) :
    (partonSlash p * γtime).IsHermitian := by
  have hLeft : (γtime * partonSlash p)ᴴ = γtime * partonSlash p := by
    have hSlash : partonSlash p = ∑ i, (η i i * p i) • γp i := by
      unfold partonSlash
      rw [gammaMatrix_eq_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (LinearMap.toMatrix chiralBasis chiralBasis).toLinearMap.map_smul_of_tower _ _
    rw [hSlash, Finset.mul_sum, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_smul, Matrix.conjTranspose_smul, star_trivial, γtime_mul_γp_adjoint]
  have hRearrange : partonSlash p * γtime = γtime * (γtime * partonSlash p) * γtime := by
    rw [← mul_assoc γtime γtime, γtime_sq, one_mul]
  change (partonSlash p * γtime)ᴴ = partonSlash p * γtime
  rw [hRearrange, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, γtime_adjoint, hLeft]
  simp only [mul_assoc]

private theorem partonSlash_sq (p : Lorentz.Vector) (hp : ⟪p, p⟫ₘ = 0) :
    partonSlash p * partonSlash p = 0 := by
  simp only [partonSlash, ← LinearMap.toMatrix_mul, gammaMatrix_mul_self, hp, zero_smul, map_zero]

private theorem partonSlash_time_anticomm (p : Lorentz.Vector) :
    partonSlash p * γtime + γtime * partonSlash p =
      (2 * (p (Sum.inl 0) : ℂ)) • 1 := by
  have heq : partonSlash (Lorentz.Vector.basis (Sum.inl 0)) = γtime := by
    simp [partonSlash, γtime, γp, gamma]
  simpa only [heq, Lorentz.Vector.minkowskiProduct_basis_right,
    minkowskiMatrix.inl_0_inl_0, one_mul] using
    parton_slash_anticomm p (Lorentz.Vector.basis (Sum.inl 0))

private theorem hermitian_two_column_factor (P : Matrix (Fin 4) (Fin 4) ℂ)
    (hP : P.IsHermitian) (hIdem : P * P = P) (hTrace : P.trace = 2) :
    ∃ V : Matrix (Fin 4) (Fin 2) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  classical
  let K := hP.eigenvectorUnitary
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun i => (hP.eigenvalues i : ℂ)
  let T := Unitary.conjStarAlgAut ℂ _ (star K)
  have hDiag : T P = D := hP.conjStarAlgAut_star_eigenvectorUnitary
  have hD : D * D = D := by rw [← hDiag, ← map_mul, hIdem]
  have hEigen (i : Fin 4) : hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A i i) hD
    have h' : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i := by
      exact_mod_cast (show (hP.eigenvalues i : ℂ) * (hP.eigenvalues i : ℂ) =
        (hP.eigenvalues i : ℂ) by
          simpa [D, Matrix.diagonal_mul_diagonal] using h)
    have hZero : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by
      rw [mul_sub, h', mul_one, sub_self]
    exact (mul_eq_zero.mp hZero).imp id sub_eq_zero.mp
  have hIndicator (i : Fin 4) :
      (hP.eigenvalues i : ℂ) = if hP.eigenvalues i = 1 then 1 else 0 := by
    rcases hEigen i with hi | hi <;> simp [hi]
  let S := {i : Fin 4 // hP.eigenvalues i = 1}
  have hCard : Fintype.card S = 2 := by
    have hSum := hP.trace_eq_sum_eigenvalues
    rw [hTrace] at hSum
    change (2 : ℂ) = ∑ i, (hP.eigenvalues i : ℂ) at hSum
    simp_rw [hIndicator] at hSum
    rw [← Finset.sum_filter] at hSum
    have hCount : ((Finset.univ.filter (fun i => hP.eigenvalues i = 1)).card : ℂ) = 2 := by
      simpa using hSum.symm
    exact_mod_cast (show (Fintype.card S : ℂ) = 2 by simpa [S, Fintype.card_subtype] using hCount)
  let e : Fin 2 ≃ S := Fintype.equivOfCardEq (by simpa using hCard.symm)
  let B : Matrix (Fin 4) (Fin 4) ℂ := K
  let V : Matrix (Fin 4) (Fin 2) ℂ := fun i s => B i (e s).1
  have hK : Bᴴ * B = 1 := Unitary.coe_star_mul_self K
  refine ⟨V, ?_, ?_⟩
  · ext s t
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A (e s).1 (e t).1) hK
    have hEq : (e s).1 = (e t).1 ↔ s = t :=
      ⟨fun h => e.injective (Subtype.ext h), fun h => congrArg (fun j => (e j).1) h⟩
    change (∑ j, star (B j (e s).1) * B j (e t).1) = (1 : Matrix (Fin 2) (Fin 2) ℂ) s t
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hEq] using h
  · have hSpectral : P = B * D * Bᴴ := by
      have h := hP.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
      exact h
    rw [hSpectral]
    ext i j
    have hd (i k : Fin 4) : (B * D) i k = B i k * (hP.eigenvalues k : ℂ) := by
      simp [D, Matrix.mul_diagonal]
    change (∑ s, B i (e s).1 * star (B j (e s).1)) =
      ∑ k, (B * D) i k * star (B j k)
    simp_rw [hd, hIndicator, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    rw [← Finset.sum_subtype_eq_sum_filter]
    rw [Finset.subtype_univ]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Every future-directed nonzero null momentum has an actual normalized
two-spinor resolution of its free Dirac equation. -/
theorem parton_massless_spin_pair_exists (p : Lorentz.Vector)
    (hp : ⟪p, p⟫ₘ = 0) (hE : 0 < p (Sum.inl 0)) :
    ∃ U : Matrix (Fin 4) (Fin 2) ℂ, PartonMasslessSpinPair p U := by
  let S := partonSlash p
  let E : ℝ := 2 * p (Sum.inl 0)
  let P : Matrix (Fin 4) (Fin 4) ℂ := ((E : ℂ)⁻¹) • (S * γtime)
  have hPos : 0 < E := by dsimp [E]; positivity
  have hE0 : (E : ℂ) ≠ 0 := by exact_mod_cast hPos.ne'
  have hA : S * γtime + γtime * S = (E : ℂ) • 1 := by
    simpa [S, E] using partonSlash_time_anticomm p
  have hQ : S * S = 0 := partonSlash_sq p hp
  have hPG : γtime * S = (E : ℂ) • 1 - S * γtime := by
    apply eq_sub_of_add_eq
    rw [add_comm, hA]
  have hUnscaled : (S * γtime) * (S * γtime) = (E : ℂ) • (S * γtime) := by
    calc
      (S * γtime) * (S * γtime) = S * (γtime * S) * γtime := by noncomm_ring
      _ = (E : ℂ) • (S * γtime) := by
        rw [hPG, mul_sub, Matrix.mul_smul, mul_one, ← mul_assoc S S, hQ, zero_mul, sub_zero,
          Matrix.smul_mul]
  have hIdem : P * P = P := by
    change (((E : ℂ)⁻¹) • (S * γtime)) * (((E : ℂ)⁻¹) • (S * γtime)) =
      ((E : ℂ)⁻¹) • (S * γtime)
    simp only [Matrix.smul_mul, Matrix.mul_smul, hUnscaled, smul_smul]
    simp [mul_assoc, hE0]
  have hHerm : P.IsHermitian := by
    change ((((E : ℂ)⁻¹) • (S * γtime))ᴴ) = ((E : ℂ)⁻¹) • (S * γtime)
    have hStar : star ((E : ℂ)⁻¹) = (E : ℂ)⁻¹ := by simp [Complex.star_def]
    rw [Matrix.conjTranspose_smul, hStar, (partonSlash_right_γtime_Hermitian p).eq]
  have hTraceS : (S * γtime).trace = 2 * (E : ℂ) := by
    have h := congrArg Matrix.trace hA
    rw [Matrix.trace_add, Matrix.trace_mul_comm γtime S, Matrix.trace_smul, Matrix.trace_one] at h
    change (S * γtime).trace + (S * γtime).trace = (E : ℂ) * (Fintype.card (Fin 4) : ℂ) at h
    norm_num only [Fintype.card_fin, Nat.cast_ofNat] at h
    linear_combination h / 2
  have hTrace : P.trace = 2 := by
    change (((E : ℂ)⁻¹) • (S * γtime)).trace = 2
    rw [Matrix.trace_smul, hTraceS, smul_eq_mul]
    field_simp
  obtain ⟨V, hV, hVV⟩ := hermitian_two_column_factor P hHerm hIdem hTrace
  let U : Matrix (Fin 4) (Fin 2) ℂ := (Real.sqrt E : ℂ) • V
  have hSqrt : (Real.sqrt E : ℂ) * (Real.sqrt E : ℂ) = (E : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hPos.le)
  have hStarSqrt : star (Real.sqrt E : ℂ) = (Real.sqrt E : ℂ) := by simp [Complex.star_def]
  have hU : Uᴴ * U = (E : ℂ) • 1 := by
    change ((Real.sqrt E : ℂ) • V)ᴴ * ((Real.sqrt E : ℂ) • V) = _
    rw [Matrix.conjTranspose_smul, hStarSqrt, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hSqrt, hV]
  have hUU : U * Uᴴ = S * γtime := by
    change ((Real.sqrt E : ℂ) • V) * ((Real.sqrt E : ℂ) • V)ᴴ = _
    rw [Matrix.conjTranspose_smul, hStarSqrt, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hSqrt, hVV]
    simp [P, smul_smul, hE0]
  refine ⟨U, ?_⟩
  change S * U = 0 ∧ Uᴴ * U = (2 * (p (Sum.inl 0) : ℂ)) • 1 ∧ U * Uᴴ * γtime = S
  have hRange : (S * γtime) * U = (E : ℂ) • U := by
    rw [← hUU, Matrix.mul_assoc, hU, Matrix.mul_smul, Matrix.mul_one]
  have hKernel : S * ((E : ℂ) • U) = 0 := by
    rw [← hRange, ← Matrix.mul_assoc S (S * γtime), ← Matrix.mul_assoc S S, hQ, Matrix.zero_mul, Matrix.zero_mul]
  rw [Matrix.mul_smul, smul_eq_zero] at hKernel
  refine ⟨hKernel.resolve_left hE0, ?_, ?_⟩
  · simpa [E] using hU
  · rw [hUU, mul_assoc, γtime_sq, mul_one]

private theorem partonSlash_raised_basis (μ : Fin 1 ⊕ Fin 3) :
    partonSlash (η μ μ • Lorentz.Vector.basis μ) = γp μ := by
  change LinearMap.toMatrix chiralBasis chiralBasis (gammaMatrix (η μ μ • _)) =
    LinearMap.toMatrix chiralBasis chiralBasis (η μ μ • gammaMatrix (Lorentz.Vector.basis μ))
  rw [map_smul]

private theorem minkowski_dot_raised_basis (p : Lorentz.Vector) (μ : Fin 1 ⊕ Fin 3) :
    ⟪p, η μ μ • Lorentz.Vector.basis μ⟫ₘ = p μ := by
  rw [map_smul, Lorentz.Vector.minkowskiProduct_basis_right]
  fin_cases μ <;> simp

private theorem minkowski_dot_raised_pair (μ ν : Fin 1 ⊕ Fin 3) :
    ⟪η μ μ • Lorentz.Vector.basis μ, η ν ν • Lorentz.Vector.basis ν⟫ₘ = η μ ν := by
  rw [minkowski_dot_raised_basis, Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply]
  by_cases h : μ = ν
  · subst ν
    simp
  · simp [h, Ne.symm h, minkowskiMatrix.off_diag_zero h]

private theorem disDot_of_vector (p q : Lorentz.Vector) :
    disDot (fun μ => p μ) (fun μ => q μ) = ⟪p, q⟫ₘ := by
  rw [Lorentz.Vector.minkowskiProduct_toCoord_minkowskiMatrix, disDot]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Finset.sum_eq_single μ]
  · intro ν _ hν
    rw [minkowskiMatrix.off_diag_zero (Ne.symm hν), zero_mul, zero_mul]
  · simp

/-- The actual unpolarized one-body current product has the normalization of
the reduced spin-half numerator used by the hadronic shell theorem. -/
theorem parton_massless_spin_pair_current_response (p p' : Lorentz.Vector)
    (U V : Matrix (Fin 4) (Fin 2) ℂ) (hU : PartonMasslessSpinPair p U)
    (hV : PartonMasslessSpinPair p' V) (μ ν : Fin 1 ⊕ Fin 3) :
    partonImpulseSpinResponse (partonMasslessCurrent U V μ) (partonMasslessCurrent U V ν) =
      2 * spinHalfPartonNumerator (fun k => p k) (fun k => p' k) μ ν := by
  let J (i : Fin 1 ⊕ Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := Vᴴ * (γtime * γp i) * U
  have hGram (i : Fin 1 ⊕ Fin 3) (s t : Fin 2) : partonMasslessCurrent U V i s t = J i t s := by
    simp only [partonMasslessCurrent, J, γtime, γp, Matrix.mul_assoc]
  have hSpinTrace :
      (∑ s, ∑ t, star (partonMasslessCurrent U V μ s t) * partonMasslessCurrent U V ν s t) =
        ((J μ)ᴴ * J ν).trace := by
    simp only [hGram, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hCompleteU : U * Uᴴ * γtime = partonSlash p := hU.2.2
  have hCompleteV : V * Vᴴ * γtime = partonSlash p' := hV.2.2
  have hTensor : ((J μ)ᴴ * J ν).trace =
      (partonSlash p' * γp ν * partonSlash p * γp μ).trace := by
    calc
      _ = ((Uᴴ * (γtime * γp μ)) * (V * Vᴴ * (γtime * γp ν) * U)).trace := by
        have hAdj : (J μ)ᴴ = Uᴴ * (γtime * γp μ) * V := by
          change (Vᴴ * (γtime * γp μ) * U)ᴴ = _
          rw [Matrix.conjTranspose_mul (Vᴴ * (γtime * γp μ)) U,
            Matrix.conjTranspose_mul Vᴴ (γtime * γp μ), γtime_mul_γp_adjoint,
            Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
        rw [hAdj]
        simp only [J, Matrix.mul_assoc]
      _ = ((V * Vᴴ * (γtime * γp ν) * U) * (Uᴴ * (γtime * γp μ))).trace :=
        Matrix.trace_mul_comm _ _
      _ = ((V * Vᴴ * γtime * γp ν) * (U * Uᴴ * γtime * γp μ)).trace := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hCompleteU, hCompleteV]; simp only [Matrix.mul_assoc]
  let N := spinHalfPartonNumerator (fun k => p k) (fun k => p' k) μ ν
  have hCov : ((J μ)ᴴ * J ν).trace = ((4 * N : ℝ) : ℂ) := by
    rw [hTensor, ← partonSlash_raised_basis ν, ← partonSlash_raised_basis μ,
      parton_dirac_current_trace]
    have hLeft (r : Lorentz.Vector) (i : Fin 1 ⊕ Fin 3) :
        ⟪η i i • Lorentz.Vector.basis i, r⟫ₘ = r i := by
      rw [Lorentz.Vector.minkowskiProduct_symm, minkowski_dot_raised_basis]
    have hMetric : (η ν μ : ℝ) = η μ ν := by
      by_cases heq : μ = ν
      · subst ν
        rfl
      · rw [minkowskiMatrix.off_diag_zero (Ne.symm heq), minkowskiMatrix.off_diag_zero heq]
    rw [minkowski_dot_raised_basis p' ν, minkowski_dot_raised_basis p μ,
      minkowski_dot_raised_basis p' μ, minkowski_dot_raised_pair ν μ, hLeft p ν, hMetric,
      Lorentz.Vector.minkowskiProduct_symm p' p]
    dsimp [N, spinHalfPartonNumerator]
    rw [disDot_of_vector]
    push_cast
    ring
  unfold partonImpulseSpinResponse
  rw [hSpinTrace, hCov]
  have hHalf : ((4 * N : ℝ) : ℂ) / 2 = ((4 * N / 2 : ℝ) : ℂ) := by push_cast <;> rfl
  rw [hHalf, Complex.ofReal_re]
  change 4 * N / 2 = 2 * N
  ring

/-- In the tagged spectator model the Bjorken shell can use actual normalized
free massless spinors at both one-body momenta. Constant extensions of those
shell amplitudes suffice to take the regulated limit. The positive-energy
conditions specify the particle branches of both null momenta. -/
theorem parton_impulse_free_spin_hadronic_scaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (w : ι → ℝ → ℝ) (a b : ℝ) (hw : ∀ i, Continuous (w i))
    (hSupport : ∀ i ξ, ξ ∉ Set.Icc a b → w i ξ = 0)
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (hP : disDot P P = 0)
    (hPq : 0 < disDot P q) (hq : disDot q q < 0) (hEnergy : 0 < P (Sum.inl 0))
    (hExit : 0 < (-disDot q q / (2 * disDot P q)) * P (Sum.inl 0) + q (Sum.inl 0)) :
    let x := -disDot q q / (2 * disDot P q)
    let p : Lorentz.Vector := (Lorentz.Vector.valLinearEquiv 3).symm (fun k => x * P k)
    let p' : Lorentz.Vector := (Lorentz.Vector.valLinearEquiv 3).symm (fun k => x * P k + q k)
    let ρ := fun ξ : ℝ => ∑ i, e i ^ 2 * (ξ * w i ξ)
    ∃ U V : Matrix (Fin 4) (Fin 2) ℂ,
      PartonMasslessSpinPair p U ∧ PartonMasslessSpinPair p' V ∧
      (∀ μ ν, Tendsto (partonImpulseHadronicResponse e w
        (fun _ => partonMasslessCurrent U V μ) (fun _ => partonMasslessCurrent U V ν) P q) (𝓝[>] 0)
        (𝓝 ((transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν : ℝ) : ℂ))) ∧
      x * ρ x = 2 * x * (ρ x / 2) := by
  intro x p p' ρ
  have hx : 0 < x := div_pos (neg_pos.mpr hq) (by positivity)
  have hp : ⟪p, p⟫ₘ = 0 := by
    rw [← disDot_of_vector]
    change disDot (fun k => x * P k) (fun k => x * P k) = 0
    have hScale : disDot (fun k => x * P k) (fun k => x * P k) = x ^ 2 * disDot P P := by
      unfold disDot
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro μ _
      apply Finset.sum_congr rfl
      intro ν _
      ring
    rw [hScale, hP, mul_zero]
  have hp' : ⟪p', p'⟫ₘ = 0 := by
    rw [← disDot_of_vector]
    change disDot (fun k => x * P k + q k) (fun k => x * P k + q k) = 0
    rw [naive_parton_shell P q x hP hPq]
    change 2 * disDot P q * (x - x) = 0
    ring
  obtain ⟨U, hU⟩ := parton_massless_spin_pair_exists p hp (mul_pos hx hEnergy)
  obtain ⟨V, hV⟩ := parton_massless_spin_pair_exists p' hp' hExit
  refine ⟨U, V, hU, hV, ?_, by ring⟩
  intro μ ν
  exact (parton_impulse_hadronic_scaling e w (fun _ => partonMasslessCurrent U V μ)
    (fun _ => partonMasslessCurrent U V ν) a b hw hSupport (fun _ _ => continuous_const)
    (fun _ _ => continuous_const) P q hP hPq hq μ ν
    (parton_massless_spin_pair_current_response p p' U V hU hV μ ν)).1

end Coelestis.ParticlePhysics
