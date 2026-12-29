import Coelestis.SolidElectronic.WannierFourierApproximation
import Coelestis.SolidElectronic.WannierTwoColumnOrthogonalization

/-!
# BS-67 · Periodic analytic orthonormal frames from projected Fourier seeds

A uniformly independent continuous two-column seed in the range of a finite
rank-two projector is approximated by entire Fourier polynomials and projected
back into the range. The reflected Gram construction normalizes the resulting
frame on an open complex neighborhood of the real momenta. The projector is
holomorphic on a supplied open neighborhood of those momenta. The construction
does not use an entire projector or provide a prescribed holomorphic strip.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexConjugate

namespace Coelestis.SolidElectronic

private theorem projected_gram_differentiableOn {d ι : Type*} [Fintype d] [Fintype ι]
    {s : Set (d → ℂ)} (hs : IsOpen s) (hStar : ∀ z ∈ s, star z ∈ s)
    (v w : (d → ℂ) → ι → ℂ)
    (hv : ∀ i, DifferentiableOn ℂ (fun z => v z i) s)
    (hw : ∀ i, DifferentiableOn ℂ (fun z => w z i) s) :
    DifferentiableOn ℂ (wannierGramPair v w) s := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold wannierGramPair
  apply DifferentiableAt.fun_sum
  intro i _
  have h := ((hv i (star z) (hStar z hz)).differentiableAt (hs.mem_nhds (hStar z hz))).star_star
  rw [star_star] at h
  exact h.mul ((hw i z hz).differentiableAt (hs.mem_nhds hz))

private theorem projected_gram_real_self_pos {d ι : Type*} [Fintype ι]
    (v : (d → ℂ) → ι → ℂ) (x : d → ℝ) (hv : v (fun j => x j) ≠ 0) :
    0 < (wannierGramPair v v (fun j => x j)).re := by
  obtain ⟨i, hi⟩ : ∃ i, v (fun j => x j) i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  rw [wannier_gram_pair_real_self, Complex.ofReal_re]
  exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖v (fun k => (x k : ℂ)) j‖)
      (Finset.mem_univ i))

private theorem projected_gram_unit_fixed {d ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℂ) (v : (d → ℂ) → ι → ℂ) (z : d → ℂ)
    (hv : P *ᵥ v z = v z) : P *ᵥ wannierGramUnit v z = wannierGramUnit v z := by
  have h : wannierGramUnit v z = (Complex.sqrt (wannierGramPair v v z))⁻¹ • v z := by
    funext i
    simp [wannierGramUnit, div_eq_inv_mul]
  rw [h, mulVec_smul, hv]

private theorem projected_gram_matrix_orthonormal {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (x : d → ℝ)
    (hv : wannierGramPair v v (fun j => x j) = 1)
    (hw : wannierGramPair w w (fun j => x j) = 1)
    (hvw : wannierGramPair v w (fun j => x j) = 0) :
    let V : Matrix ι (Fin 2) ℂ := Matrix.of (fun i => ![v (fun j => x j) i, w (fun j => x j) i])
    Vᴴ * V = 1 := by
  let z : d → ℂ := fun j => x j
  have hReal (a b : (d → ℂ) → ι → ℂ) :
      wannierGramPair a b z = ∑ i, star (a z i) * b z i := by
    simp [wannierGramPair, z]
  have hvReal := (hReal v v).symm.trans hv
  have hwReal := (hReal w w).symm.trans hw
  have hvwReal := (hReal v w).symm.trans hvw
  have hwv : (∑ i, star (w z i) * v z i) = 0 := by
    simpa only [star_sum, star_mul, star_star, star_zero] using congrArg star hvwReal
  ext i j
  fin_cases i <;> fin_cases j
  · exact hvReal
  · exact hvwReal
  · exact hwv
  · exact hwReal

/-- A continuous uniformly independent two-column seed upgrades to a periodic
orthonormal basis of each real projector range, with holomorphic entries on
an open neighborhood of the real momenta within the projector domain. -/
theorem wannier_projected_orthonormal_rank_two {d ι : Type*} [Fintype d] [Fintype ι]
    [DecidableEq d] (P : (d → ℂ) → Matrix ι ι ℂ)
    (U : ι → Fin 2 → C(UnitAddTorus d, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hIdem : ∀ x : d → ℝ, P (fun i => x i) * P (fun i => x i) = P (fun i => x i))
    (hRank : ∀ x : d → ℝ, (P (fun i => x i)).rank = 2)
    (hFix : ∀ x : d → ℝ,
      P (fun i => x i) * Matrix.of (fun i j => U i j (wannierAngularTorus x)) =
        Matrix.of (fun i j => U i j (wannierAngularTorus x)))
    (hLower : ∀ (x : d → ℝ) (w : Fin 2 → ℂ),
      A * ‖w‖ ≤ ‖Matrix.of (fun i j => U i j (wannierAngularTorus x)) *ᵥ w‖)
    (hUpper : ∀ (x : d → ℝ) (v : ι → ℂ), ‖P (fun i => x i) *ᵥ v‖ ≤ B * ‖v‖)
    (hPer : ∀ (z : d → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (s : Set (d → ℂ)) (hs : IsOpen s) (hReal : ∀ x : d → ℝ, (fun i => (x i : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s) :
    ∃ (t : Set (d → ℂ)) (V : (d → ℂ) → Matrix ι (Fin 2) ℂ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : d → ℝ, (fun i => (x i : ℂ)) ∈ t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ i j, DifferentiableOn ℂ (fun z => V z i j) t) ∧
      ∀ x : d → ℝ, (V (fun i => x i))ᴴ * V (fun i => x i) = 1 ∧
        (V (fun i => x i)).mulVecLin.range = (P (fun i => x i)).mulVecLin.range := by
  classical
  obtain ⟨W, hWper, hWhol, hWreal⟩ :=
    wannier_projected_fourier_frame P U hA hB hIdem hFix hLower hUpper hPer s hHol
  let v (z : d → ℂ) := (W z).col 0
  let w (z : d → ℂ) := (W z).col 1
  let u := wannierGramResidual v w
  let V (z : d → ℂ) := Matrix.of (fun i => ![wannierGramUnit v z i, wannierGramUnit u z i])
  have hIndependent (x : d → ℝ) :
      v (fun j => x j) ≠ 0 ∧ ∀ c : ℂ, w (fun j => x j) ≠ c • v (fun j => x j) := by
    let z : d → ℂ := fun j => x j
    let e₀ : Fin 2 → ℂ := Pi.single 0 1
    let e₁ : Fin 2 → ℂ := Pi.single 1 1
    have h0 : W z *ᵥ e₀ = v z := mulVec_single_one _ _
    have h1 : W z *ᵥ e₁ = w z := mulVec_single_one _ _
    constructor
    · intro hz
      have he := (hWreal x).2 e₀ (h0.trans hz)
      simpa [e₀] using congrFun he 0
    · intro c hc
      have hZero : W z *ᵥ (e₁ - c • e₀) = 0 := by
        rw [mulVec_sub, mulVec_smul, h1, h0, hc, sub_self]
      have he := (hWreal x).2 _ hZero
      simpa [e₀, e₁] using congrFun he 1
  let S := s ∩ star ⁻¹' s
  have hSopen : IsOpen S := hs.inter (hs.preimage continuous_star)
  have hSstar (z : d → ℂ) (hz : z ∈ S) : star z ∈ S := ⟨hz.2, by simpa using hz.1⟩
  have hv (i : ι) : DifferentiableOn ℂ (fun z => v z i) S :=
    (hWhol i 0).mono Set.inter_subset_left
  have hw (i : ι) : DifferentiableOn ℂ (fun z => w z i) S :=
    (hWhol i 1).mono Set.inter_subset_left
  have hGv := projected_gram_differentiableOn hSopen hSstar v v hv hv
  have hGvw := projected_gram_differentiableOn hSopen hSstar v w hv hw
  have hu (i : ι) : DifferentiableOn ℂ (fun z => u z i) S :=
    (hGv.mul (hw i)).sub (hGvw.mul (hv i))
  have hGu := projected_gram_differentiableOn hSopen hSstar u u hu hu
  let t := (S ∩ {z | 0 < (wannierGramPair v v z).re}) ∩
    (S ∩ {z | 0 < (wannierGramPair u u z).re})
  have hOpen (f : (d → ℂ) → ℂ) (hf : DifferentiableOn ℂ f S) :
      IsOpen (S ∩ {z | 0 < (f z).re}) :=
    hf.continuousOn.isOpen_inter_preimage hSopen
      (isOpen_lt (show Continuous (fun _ : ℂ => (0 : ℝ)) from continuous_const)
        Complex.continuous_re)
  refine ⟨t, V, (hOpen _ hGv).inter (hOpen _ hGu), fun z hz => hz.1.1.1, ?_, ?_, ?_, ?_⟩
  · intro x
    let z : d → ℂ := fun j => x j
    have hz : z ∈ S := ⟨hReal x, by
      change star z ∈ s
      have he : star z = z := by
        funext j
        simp [z, Pi.star_apply]
      rw [he]
      exact hReal x⟩
    have hp := projected_gram_real_self_pos v x (hIndependent x).1
    have hn : wannierGramPair v v z ≠ 0 := by
      intro he
      change 0 < (wannierGramPair v v z).re at hp
      rw [he, Complex.zero_re] at hp
      exact (lt_irrefl _ hp)
    have hne := wannier_gram_residual_nonzero v w z hn (hIndependent x).2
    exact ⟨⟨hz, hp⟩, ⟨hz, projected_gram_real_self_pos u x hne⟩⟩
  · intro z j
    let τ : d → ℝ := Pi.single j (2 * Real.pi)
    have hShift (y : d → ℂ) :
        y + (fun k => (τ k : ℂ)) = Function.update y j (y j + 2 * Real.pi) := by
      funext k
      by_cases h : k = j
      · subst k
        simp [τ]
      · simp [τ, Pi.single_eq_of_ne h, Function.update_of_ne h]
    have hColPer (k : Fin 2) : Function.Periodic (fun y => (W y).col k) (fun l => (τ l : ℂ)) := by
      intro y
      rw [hShift]
      exact congrArg (fun M : Matrix ι (Fin 2) ℂ => M.col k) (hWper y j)
    have hUnitPer := wannier_gram_two_column_periodic v w τ (hColPer 0) (hColPer 1)
    have hV := hUnitPer.1 z
    have hU := hUnitPer.2 z
    rw [hShift] at hV hU
    ext i k
    fin_cases k
    · exact congrFun hV i
    · exact congrFun hU i
  · intro i j z hz
    have hzS : z ∈ S := hz.1.1
    have hN := hSopen.mem_nhds hzS
    have hvUnit := wannier_gram_unit_differentiableAt v z i
      ((hv i z hzS).differentiableAt hN) ((hGv z hzS).differentiableAt hN) hz.1.2
    have huUnit := wannier_gram_unit_differentiableAt u z i
      ((hu i z hzS).differentiableAt hN) ((hGu z hzS).differentiableAt hN) hz.2.2
    fin_cases j
    · exact hvUnit.differentiableWithinAt
    · exact huUnit.differentiableWithinAt
  · intro x
    let z : d → ℂ := fun j => x j
    obtain ⟨hNormV, hNormU, hOrth⟩ := wannier_gram_two_column_real v w x
      (hIndependent x).1 (hIndependent x).2
    have hSelfV : wannierGramPair (wannierGramUnit v) (wannierGramUnit v) z = 1 := by
      rw [wannier_gram_pair_real_self _ x, hNormV, Complex.ofReal_one]
    have hSelfU : wannierGramPair (wannierGramUnit u) (wannierGramUnit u) z = 1 := by
      rw [wannier_gram_pair_real_self _ x, hNormU, Complex.ofReal_one]
    have hOrthonormal : (V z)ᴴ * V z = 1 :=
      projected_gram_matrix_orthonormal (wannierGramUnit v) (wannierGramUnit u) x hSelfV hSelfU hOrth
    have hFixed (j : Fin 2) : P z *ᵥ (W z).col j = (W z).col j :=
      congrArg (fun M : Matrix ι (Fin 2) ℂ => M.col j) (hWreal x).1
    have hvFixed : P z *ᵥ v z = v z := hFixed 0
    have hwFixed : P z *ᵥ w z = w z := hFixed 1
    have hFixedU : P z *ᵥ u z = u z := by
      change P z *ᵥ (wannierGramPair v v z • w z - wannierGramPair v w z • v z) = _
      rw [mulVec_sub, mulVec_smul, mulVec_smul, hwFixed, hvFixed]
      rfl
    have hFixedV : P z * V z = V z := by
      ext i j
      fin_cases j
      · exact congrFun (projected_gram_unit_fixed (P z) v z hvFixed) i
      · exact congrFun (projected_gram_unit_fixed (P z) u z hFixedU) i
    refine ⟨hOrthonormal, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
    · rintro y ⟨c, rfl⟩
      refine ⟨V z *ᵥ c, ?_⟩
      change P z *ᵥ (V z *ᵥ c) = V z *ᵥ c
      rw [mulVec_mulVec, hFixedV]
    · have hLeft : Function.LeftInverse (fun y : ι → ℂ => (V z)ᴴ *ᵥ y) (V z).mulVecLin := by
        intro c
        change (V z)ᴴ *ᵥ (V z *ᵥ c) = c
        rw [mulVec_mulVec, hOrthonormal, one_mulVec]
      rw [finrank_range_mulVecLin (P z), hRank x, LinearMap.finrank_range_of_inj hLeft.injective,
        Module.finrank_pi, Fintype.card_fin]

end Coelestis.SolidElectronic
