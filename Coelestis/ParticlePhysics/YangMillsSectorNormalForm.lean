import Coelestis.ParticlePhysics.YangMillsRegularizedLimit

set_option autoImplicit false

/-!
# PP-13: orthogonal normal form of a constant abelian field and general covariantly constant backgrounds

Fifth step of the PP-13 derivation chain.

* **Normal form.** A real antisymmetric `4 × 4` matrix acts skew-adjointly on `ℝ⁴`
  (`toEuclideanLin_skew`). An eigenvector `u` of the symmetric operator `-F²` with `Fu ≠ 0`
  spans with `Fu` an invariant plane; its orthogonal complement is invariant and two-dimensional,
  where any orthonormal pair is adapted (`exists_adapted_frame`). Hence an orthogonal `Q` brings
  `F` to the two-plane block form `twoPlaneBlock b c` (`antisymm_normal_form`).
* **Invariance.** `Σ_μν F_μν² = -tr F²` (`sumSq_eq_neg_trace`) is invariant under orthogonal
  rotation (`sumSq_orthogonal_invariant`), and equals `2b² + 2c²` for the block form
  (`sumSq_twoPlaneBlock`). So the Seeley–DeWitt density of one abelian sector
  (`sector_seeleyDeWittA2`) equals the spectral two-plane coefficient of its normal form
  (`sector_heatKernel_normal_form`).
* **General covariantly constant backgrounds.** Combining the unitary Cartan reduction of
  `YangMillsRegularizedLimit` with the sector normal form: for every background whose curvature
  is antisymmetric in `μν`, skew-Hermitian, has commuting components and commutes with a
  Hermitian `E`, there are real two-plane data whose spectral heat-trace coefficient equals
  `seeleyDeWittA2 Ω E` (`covariantlyConstant_heatKernel_coefficient`).

Setting: flat Euclidean `ℝ⁴`, constant fields, natural units. The rotation acts on the
frame; the spectral heat trace of a sector is computed in its adapted frame. Not covered: Euclidean
covariance of the continuum Laplacian under the rotation (the spectrum of `-D²` in the rotated
frame is taken as that of the rotated field, which is the definition of the adapted frame).
-/

namespace Coelestis.ParticlePhysics

open Matrix Filter Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- A real antisymmetric matrix acts skew-adjointly on Euclidean space. -/
theorem toEuclideanLin_skew (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) (x y : E4) :
    inner ℝ (toEuclideanLin M x) y = -inner ℝ x (toEuclideanLin M y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_trivial]
  rw [dotProduct_mulVec, ← mulVec_transpose, hAnti, neg_mulVec, neg_dotProduct,
    dotProduct_comm]

/-- Orthonormal frame adapted to a real antisymmetric `4 × 4` matrix: `M e₀ = b e₁`,
  `M e₁ = -b e₀`, `M f₀ = c f₁`, `M f₁ = -c f₀`. -/
theorem exists_adapted_frame (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) :
    ∃ g : Fin 4 → E4, Orthonormal ℝ g ∧ ∃ b c : ℝ,
      toEuclideanLin M (g 0) = b • g 1 ∧ toEuclideanLin M (g 1) = (-b) • g 0 ∧
      toEuclideanLin M (g 2) = c • g 3 ∧ toEuclideanLin M (g 3) = (-c) • g 2 := by
  classical
  set T : E4 →ₗ[ℝ] E4 := toEuclideanLin M
  have hSkew : ∀ x y, inner ℝ (T x) y = -inner ℝ x (T y) := toEuclideanLin_skew M hAnti
  have hSelf : ∀ x, inner ℝ x (T x) = 0 := by
    intro x
    have h := hSkew x x
    rw [real_inner_comm] at h
    linarith
  by_cases hT : T = 0
  · refine ⟨EuclideanSpace.basisFun (Fin 4) ℝ, (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal,
      0, 0, ?_⟩
    simp [hT]
  -- an eigenvector of the symmetric operator `-T²` not killed by `T`
  set S : E4 →ₗ[ℝ] E4 := -(T ∘ₗ T)
  have hS : S.IsSymmetric := by
    intro x y
    simp only [S, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_left, inner_neg_right]
    rw [hSkew, hSkew x (T y)]
    ring
  have hn : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  set v := hS.eigenvectorBasis hn
  obtain ⟨j, hj⟩ : ∃ j, T (v j) ≠ 0 := by
    by_contra hAll
    push Not at hAll
    exact hT (v.toBasis.ext fun j => by simpa using hAll j)
  set u := v j
  have hu1 : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, v.orthonormal.1 j, one_pow]
  set b := ‖T u‖
  have hb : 0 < b := norm_pos_iff.mpr hj
  have hEig : S u = (hS.eigenvalues hn j : ℝ) • u := hS.apply_eigenvectorBasis hn j
  have hLam : (hS.eigenvalues hn j : ℝ) = b ^ 2 := by
    have h1 : inner ℝ u (S u) = (hS.eigenvalues hn j : ℝ) := by
      rw [hEig, inner_smul_right, hu1, mul_one]
    have h2 : inner ℝ u (S u) = b ^ 2 := by
      simp only [S, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_right]
      rw [← hSkew u (T u), real_inner_self_eq_norm_sq]
    linarith
  set e0 := u
  set e1 := b⁻¹ • T u
  have hTe0 : T e0 = b • e1 := by
    simp only [e1, smul_smul, mul_inv_cancel₀ hb.ne', one_smul, e0]
  have hTTu : T (T u) = (-(b ^ 2)) • u := by
    have h := hEig
    simp only [S, LinearMap.neg_apply, LinearMap.comp_apply, hLam] at h
    rw [neg_smul, ← h, neg_neg]
  have hTe1 : T e1 = (-b) • e0 := by
    simp only [e1, map_smul, hTTu, smul_smul, e0]
    congr 1
    field_simp
  have h00 : inner ℝ e0 e0 = 1 := hu1
  have h01 : inner ℝ e0 e1 = 0 := by
    simp only [e1, inner_smul_right, e0, hSelf u, mul_zero]
  have h10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm, h01]
  have h11 : inner ℝ e1 e1 = 1 := by
    simp only [e1, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
    field_simp
    rfl
  clear_value e1 e0
  have hn0 : ‖e0‖ = 1 := by
    have h := h00; rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e0) two_ne_zero).mp h
  have hn1 : ‖e1‖ = 1 := by
    have h := h11; rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e1) two_ne_zero).mp h
  have hE : Orthonormal ℝ ![e0, e1] := by
    rw [orthonormal_iff_ite]
    intro p q
    fin_cases p <;> fin_cases q <;> simp [h00, h01, h10, h11, hn0, hn1]
  set W : Submodule ℝ E4 := Submodule.span ℝ (Set.range ![e0, e1])
  have hW : Module.finrank ℝ W = 2 := by
    rw [finrank_span_eq_card hE.linearIndependent]; simp
  have hW' : Module.finrank ℝ Wᗮ = 2 := by
    have := W.finrank_add_finrank_orthogonal
    rw [hW, hn] at this; omega
  have he0 : e0 ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have he1 : e1 ∈ W := Submodule.subset_span ⟨1, rfl⟩
  have hInv : ∀ w ∈ W, T w ∈ W := by
    intro w hw
    refine Submodule.span_induction (p := fun w _ => T w ∈ W) ?_ ?_ ?_ ?_ hw
    · rintro x ⟨i, rfl⟩
      fin_cases i
      · simpa [hTe0] using W.smul_mem b he1
      · simpa [hTe1] using W.smul_mem (-b) he0
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
    · intro r x _ hx; rw [map_smul]; exact W.smul_mem r hx
  have hInvPerp : ∀ x ∈ Wᗮ, T x ∈ Wᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro w hw
    have h := hSkew w x
    rw [Submodule.inner_right_of_mem_orthogonal (hInv w hw) hx] at h
    linarith
  set B := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hW')
  set f0 : E4 := (B 0 : E4)
  set f1 : E4 := (B 1 : E4)
  have hExp : ∀ x ∈ Wᗮ, x = inner ℝ f0 x • f0 + inner ℝ f1 x • f1 := by
    intro x hx
    have h := B.sum_repr' ⟨x, hx⟩
    have h' := congrArg (fun y : Wᗮ => (y : E4)) h
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_inner] at h'
    exact h'.symm
  have hf0 : f0 ∈ Wᗮ := (B 0).2
  have hf1 : f1 ∈ Wᗮ := (B 1).2
  obtain ⟨c, hcDef⟩ : ∃ c, c = inner ℝ f1 (T f0) := ⟨_, rfl⟩
  have hTf0 : T f0 = c • f1 := by
    rw [hExp _ (hInvPerp f0 hf0), hSelf f0, zero_smul, zero_add, hcDef]
  have hc' : inner ℝ f0 (T f1) = -c := by
    have h := hSkew f0 f1
    rw [real_inner_comm] at h
    linarith
  have hTf1 : T f1 = (-c) • f0 := by
    rw [hExp _ (hInvPerp f1 hf1), hSelf f1, zero_smul, add_zero, hc']
  have hBon : Orthonormal ℝ fun i => (B i : E4) := by
    have := B.orthonormal
    rw [orthonormal_iff_ite] at this ⊢
    intro p q
    rw [← Submodule.coe_inner]
    exact this p q
  have g00 : inner ℝ f0 f0 = 1 := by simpa using (orthonormal_iff_ite.mp hBon) 0 0
  have g01 : inner ℝ f0 f1 = 0 := by simpa using (orthonormal_iff_ite.mp hBon) 0 1
  have g10 : inner ℝ f1 f0 = 0 := by simpa using (orthonormal_iff_ite.mp hBon) 1 0
  have g11 : inner ℝ f1 f1 = 1 := by simpa using (orthonormal_iff_ite.mp hBon) 1 1
  have x1 : inner ℝ e0 f0 = 0 := Submodule.inner_right_of_mem_orthogonal he0 hf0
  have x2 : inner ℝ e0 f1 = 0 := Submodule.inner_right_of_mem_orthogonal he0 hf1
  have x3 : inner ℝ e1 f0 = 0 := Submodule.inner_right_of_mem_orthogonal he1 hf0
  have x4 : inner ℝ e1 f1 = 0 := Submodule.inner_right_of_mem_orthogonal he1 hf1
  have y1 : inner ℝ f0 e0 = 0 := by rw [real_inner_comm, x1]
  have y2 : inner ℝ f1 e0 = 0 := by rw [real_inner_comm, x2]
  have y3 : inner ℝ f0 e1 = 0 := by rw [real_inner_comm, x3]
  have y4 : inner ℝ f1 e1 = 0 := by rw [real_inner_comm, x4]
  clear_value f0 f1
  have m0 : ‖f0‖ = 1 := by
    have h := g00; rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg f0) two_ne_zero).mp h
  have m1 : ‖f1‖ = 1 := by
    have h := g11; rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg f1) two_ne_zero).mp h
  refine ⟨![e0, e1, f0, f1], ?_, b, c, hTe0, hTe1, hTf0, hTf1⟩
  clear hExp hInvPerp hInv hBon hcDef hTTu hEig hLam hE hTf0 hTf1 hTe0 hTe1 hc'
  rw [orthonormal_iff_ite]
  intro p q
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      ↓reduceIte, Fin.reduceEq] <;>
    simp [h00, h01, h10, h11, g00, g01, g10, g11, x1, x2, x3, x4, y1, y2, y3, y4, hn0, hn1, m0, m1]

/-- The two-plane block form with field `b` in the `0–1` plane and `c` in the `2–3` plane. -/
def twoPlaneBlock (b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -b, 0, 0; b, 0, 0, 0; 0, 0, 0, -c; 0, 0, c, 0]

/-- **Normal form of a real antisymmetric `4 × 4` matrix**: an orthogonal `Q` brings `F` to the
  two-plane block form, `Qᵀ F Q = twoPlaneBlock b c`. -/
theorem antisymm_normal_form (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℝ, Qᵀ * Q = 1 ∧ ∃ b c : ℝ, Qᵀ * M * Q = twoPlaneBlock b c := by
  obtain ⟨g, hg, b, c, h0, h1, h2, h3⟩ := exists_adapted_frame M hAnti
  set Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i k => g k i
  have hQQ : Qᵀ * Q = 1 := by
    ext k l
    have h := (orthonormal_iff_ite.mp hg) l k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [star_trivial, dotProduct] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Q, transpose_apply, of_apply]
    rw [h]
    by_cases hkl : k = l
    · simp [hkl]
    · simp [hkl, Ne.symm hkl]
  have hCol : ∀ k i, (M * Q) i k = ((toEuclideanLin M) (g k)) i := by
    intro k i
    simp [Q, Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct]
  have hMQ : M * Q = Q * twoPlaneBlock b c := by
    ext i k
    rw [hCol, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases k <;> simp [twoPlaneBlock, Q, h0, h1, h2, h3] <;> ring
  refine ⟨Q, hQQ, b, c, ?_⟩
  rw [Matrix.mul_assoc, hMQ, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]

/-- For an antisymmetric matrix, `Σ_μν F_μν² = -tr(F F)`. -/
theorem sumSq_eq_neg_trace (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) :
    ∑ μ, ∑ ν, M μ ν ^ 2 = -trace (M * M) := by
  have hEntry : ∀ μ ν, M ν μ = -M μ ν := fun μ ν => by
    have := congrArg (fun A => A μ ν) hAnti
    simpa using this
  simp only [trace, diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [hEntry ν μ]; ring

/-- `Σ_μν F_μν²` is invariant under orthogonal rotations. -/
theorem sumSq_orthogonal_invariant (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M)
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (hQQ : Qᵀ * Q = 1) :
    ∑ μ, ∑ ν, (Qᵀ * M * Q) μ ν ^ 2 = ∑ μ, ∑ ν, M μ ν ^ 2 := by
  have hQQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQQ
  have hAnti' : (Qᵀ * M * Q)ᵀ = -(Qᵀ * M * Q) := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hAnti]
    simp [Matrix.mul_assoc]
  rw [sumSq_eq_neg_trace _ hAnti', sumSq_eq_neg_trace _ hAnti]
  congr 1
  have h : Qᵀ * M * Q * (Qᵀ * M * Q) = Qᵀ * (M * M) * Q := by
    calc Qᵀ * M * Q * (Qᵀ * M * Q) = Qᵀ * M * (Q * Qᵀ) * M * Q := by
          simp only [Matrix.mul_assoc]
      _ = Qᵀ * (M * M) * Q := by rw [hQQ', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h, trace_mul_comm, ← Matrix.mul_assoc, hQQ', Matrix.one_mul]

/-- The block form has `Σ F² = 2b² + 2c²`. -/
theorem sumSq_twoPlaneBlock (b c : ℝ) :
    ∑ μ, ∑ ν, twoPlaneBlock b c μ ν ^ 2 = 2 * b ^ 2 + 2 * c ^ 2 := by
  simp [twoPlaneBlock, Fin.sum_univ_four]
  ring

/-- Seeley–DeWitt density of one abelian sector with real field strength `F` (`Ω = -iF`) and
  spin coupling `e`: `-(1/12) Σ F² + ½ e²`. -/
theorem sector_seeleyDeWittA2 (M : Matrix (Fin 4) (Fin 4) ℝ) (e : ℝ) :
    seeleyDeWittA2 (fun μ ν => diagonal fun _ : Fin 1 => -Complex.I * (M μ ν : ℂ))
        (diagonal fun _ => (e : ℂ)) =
      ((-(1 / 12) * ∑ μ, ∑ ν, M μ ν ^ 2 + e ^ 2 / 2 : ℝ) : ℂ) := by
  rw [seeleyDeWittA2_diagonal (fun μ ν _ => -Complex.I * (M μ ν : ℂ)) (fun _ => (e : ℂ))]
  have hsq : ∀ x : ℂ, (-Complex.I * x) ^ 2 = -x ^ 2 := by
    intro x; linear_combination x ^ 2 * Complex.I_sq
  simp only [Finset.univ_unique, Finset.sum_singleton, hsq, Finset.sum_neg_distrib]
  push_cast
  ring

/-- **Every abelian sector reduces to the two-plane spectrum.** For any real antisymmetric `F`
  there is an orthogonal frame in which `F` has the two-plane form, and the spectral two-plane
  heat-trace coefficient in that frame equals the Seeley–DeWitt density of the original sector. -/
theorem sector_heatKernel_normal_form (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) (e : ℝ) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℝ, Qᵀ * Q = 1 ∧ ∃ b c : ℝ, Qᵀ * M * Q = twoPlaneBlock b c ∧
      Tendsto (fun s => (((16 * Real.pi ^ 2 * s ^ 2 *
          twoPlaneHeatTrace (fun _ : Fin 1 => b) (fun _ => c) (fun _ => e) s - 1
          - s * ∑ _j : Fin 1, e) / s ^ 2 : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (seeleyDeWittA2 (fun μ ν => diagonal fun _ : Fin 1 => -Complex.I * (M μ ν : ℂ))
          (diagonal fun _ => (e : ℂ)))) := by
  obtain ⟨Q, hQQ, b, c, hNF⟩ := antisymm_normal_form M hAnti
  refine ⟨Q, hQQ, b, c, hNF, ?_⟩
  have h := twoPlane_heatKernel_coefficient (fun _ : Fin 1 => b) (fun _ => c) (fun _ => e)
  rw [seeleyDeWittA2_twoPlane] at h
  rw [sector_seeleyDeWittA2, ← sumSq_orthogonal_invariant M hAnti Q hQQ, hNF, sumSq_twoPlaneBlock]
  convert h using 3
  · simp
  · simp only [Finset.univ_unique, Finset.sum_singleton]; ring

/-- **Heat-kernel coefficient for every covariantly constant background.** If the curvature is
  antisymmetric in its indices, skew-Hermitian, has commuting components, and `E` is Hermitian and
  commutes with it, then there are real two-plane data `b, c, e` (one per Cartan sector, from the
  unitary reduction and the orthogonal normal form of each sector) whose spectral two-plane
  heat-trace coefficient equals `seeleyDeWittA2 Ω E`. -/
theorem covariantlyConstant_heatKernel_coefficient {k : ℕ}
    (Ω : Fin 4 → Fin 4 → Matrix (Fin k) (Fin k) ℂ) (E : Matrix (Fin k) (Fin k) ℂ)
    (hAntiΩ : ∀ μ ν, Ω ν μ = -Ω μ ν) (hSkew : ∀ μ ν, (Ω μ ν)ᴴ = -Ω μ ν)
    (hEHerm : E.IsHermitian) (hComm : ∀ μ ν ρ σ, Commute (Ω μ ν) (Ω ρ σ))
    (hCommE : ∀ μ ν, Commute E (Ω μ ν)) :
    ∃ b c e : Fin k → ℝ,
      Tendsto (fun s => (((16 * Real.pi ^ 2 * s ^ 2 * twoPlaneHeatTrace b c e s - k
          - s * ∑ j, e j) / s ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (seeleyDeWittA2 Ω E)) := by
  obtain ⟨U, hU, hU', f, eps, hf, heps, hA2⟩ :=
    covariantlyConstant_cartan_reduction Ω E hSkew hEHerm hComm hCommE
  -- the diagonal entries are imaginary, antisymmetric in `μν`, and `eps` is real
  have hConj : ∀ X : Matrix (Fin k) (Fin k) ℂ, (star U * X * U)ᴴ = star U * Xᴴ * U := by
    intro X
    rw [conjTranspose_mul, conjTranspose_mul, Matrix.star_eq_conjTranspose,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hDiagEntry : ∀ (d : Fin k → ℂ) j, diagonal d j j = d j := fun d j => diagonal_apply_eq d j
  have hIm : ∀ μ ν j, (f μ ν j).re = 0 := by
    intro μ ν j
    have h := hConj (Ω μ ν)
    rw [hSkew, Matrix.mul_neg, Matrix.neg_mul, hf μ ν] at h
    have h' := congrArg (fun A => A j j) h
    simp only [conjTranspose_apply, Matrix.neg_apply, hDiagEntry] at h'
    have := congrArg Complex.re h'
    simp at this
    linarith
  have hAntiF : ∀ μ ν j, f ν μ j = -f μ ν j := by
    intro μ ν j
    have h := congrArg (fun X => star U * X * U) (hAntiΩ μ ν)
    simp only [Matrix.mul_neg, Matrix.neg_mul, hf] at h
    have h' := congrArg (fun A => A j j) h
    simpa [hDiagEntry] using h'
  have hReal : ∀ j, (eps j).im = 0 := by
    intro j
    have h := hConj E
    rw [hEHerm.eq, heps] at h
    have h' := congrArg (fun A => A j j) h
    simp only [conjTranspose_apply, hDiagEntry] at h'
    have := congrArg Complex.im h'
    simp at this
    linarith
  set Mj : Fin k → Matrix (Fin 4) (Fin 4) ℝ := fun j => Matrix.of fun μ ν => -(f μ ν j).im
  have hMjAnti : ∀ j, (Mj j)ᵀ = -Mj j := by
    intro j; ext μ ν
    simp [Mj, hAntiF μ ν j]
  have hfM : ∀ μ ν j, f μ ν j = -Complex.I * ((Mj j μ ν : ℝ) : ℂ) := by
    intro μ ν j
    apply Complex.ext <;> simp [Mj, hIm μ ν j]
  have hepsR : ∀ j, eps j = ((eps j).re : ℂ) := fun j => by
    apply Complex.ext <;> simp [hReal j]
  choose Q hQQ b c hNF using fun j => antisymm_normal_form (Mj j) (hMjAnti j)
  refine ⟨b, c, fun j => (eps j).re, ?_⟩
  have h := twoPlane_heatKernel_coefficient b c (fun j => (eps j).re)
  rw [seeleyDeWittA2_twoPlane] at h
  convert h using 2
  rw [hA2, seeleyDeWittA2_diagonal]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have hS := sumSq_orthogonal_invariant (Mj j) (hMjAnti j) (Q j) (hQQ j)
  rw [hNF j, sumSq_twoPlaneBlock] at hS
  have hSC : ∑ μ, ∑ ν, ((Mj j μ ν : ℝ) : ℂ) ^ 2 = 2 * (b j : ℂ) ^ 2 + 2 * (c j : ℂ) ^ 2 := by
    exact_mod_cast hS.symm
  have hsq : ∀ x : ℂ, (-Complex.I * x) ^ 2 = -x ^ 2 := by
    intro x; linear_combination x ^ 2 * Complex.I_sq
  simp only [hfM, hsq, Finset.sum_neg_distrib, hSC]
  rw [hepsR j]
  simp only [Complex.ofReal_re]
  ring

end Coelestis.ParticlePhysics
