import Coelestis.DFT.OptimizedEffectivePotentialProjectorAssembly
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import CoelestisShared.FiniteMatrixRieszProjector
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# DF-20 · The real finite-lattice Fermi projector

For a real symmetric finite-lattice Kohn–Sham Hamiltonian (H₀ + \operatorname{diag}v),
the spectral indicator below a fixed Fermi energy defines the occupied projector.
A spectral gap at the reference potential lets a single Riesz contour represent
this projector locally, which gives differentiability with respect to the local
potential. The real projector agrees with the density matrix of any reference
occupied eigenbasis selected by the cut.

For the explicit exchange-only Hartree–Fock energy on that projector, a local
minimum implies the OEP equation. Individual eigenvalues within the occupied
space may repeat. Existence of the local minimum and the continuum OEP equation
remain outside this version.
-/

set_option autoImplicit false

open Matrix Set Metric Filter Coelestis.SolidElectronic
open scoped Matrix Topology

namespace Coelestis.DFT

variable {S O A : Type*} [Fintype S] [Fintype O] [Fintype A]

/-- The spectral projector onto energies strictly below the Fermi cut,
defined by the real Hermitian matrix functional calculus. -/
noncomputable def oepFermiProjector [DecidableEq S] (μ : ℝ) (H : Matrix S S ℝ) :
    Matrix S S ℝ :=
  cfc (fun e : ℝ => if e < μ then (1 : ℝ) else 0) H

private lemma oep_affine_isHermitian [DecidableEq S] (H₀ : Matrix S S ℝ)
    (hSym : ∀ x y, H₀ x y = H₀ y x) (u : S → ℝ) : (H₀ + Matrix.diagonal u).IsHermitian := by
  have h₀ : H₀.IsHermitian := by
    ext x y
    simpa [Matrix.conjTranspose_apply] using hSym y x
  exact h₀.add (isHermitian_diagonal_iff.mpr fun _ => rfl)

private noncomputable def oepComplexify [DecidableEq S] : Matrix S S ℝ →⋆ₐ[ℝ] Matrix S S ℂ where
  toAlgHom := (Algebra.ofId ℝ ℂ).mapMatrix
  map_star' H := by
    ext x y
    change ((star (H y x) : ℝ) : ℂ) = star ((H y x : ℝ) : ℂ)
    simp

private lemma oepComplexify_apply [DecidableEq S] (H : Matrix S S ℝ) (x y : S) :
    oepComplexify H x y = (H x y : ℂ) := rfl

open scoped Matrix.Norms.L2Operator in
private lemma oep_spectrum_eventually_in_cut [DecidableEq S] (H₀ : Matrix S S ℝ)
    (v : S → ℝ) (μ : ℝ) (hGap : μ ∉ spectrum ℝ (H₀ + Matrix.diagonal v)) :
    ∃ L, L < μ ∧ ∀ᶠ u : S → ℝ in 𝓝 v, spectrum ℝ (H₀ + Matrix.diagonal u) ⊆ Ioi L \ {μ} := by
  let K (u : S → ℝ) := H₀ + Matrix.diagonal u
  let L := min μ (-‖K v‖) - 1
  have hLμ : L < μ := by dsimp [L]; linarith [min_le_left μ (-‖K v‖)]
  have hKL : spectrum ℝ (K v) ⊆ Ioi L \ {μ} := by
    intro e he
    have hn : ‖e‖ ≤ ‖K v‖ := spectrum.norm_le_norm_of_mem he
    have hneg := neg_le_abs e
    rw [Real.norm_eq_abs] at hn
    refine ⟨?_, ?_⟩
    · change min μ (-‖K v‖) - 1 < e
      linarith [min_le_right μ (-‖K v‖)]
    · intro heμ
      exact hGap ((mem_singleton_iff.mp heμ) ▸ he)
  have hOpen : IsOpen (Ioi L \ {μ}) := isOpen_Ioi.sdiff isClosed_singleton
  have hNear := (upperHemicontinuous_spectrum ℝ (Matrix S S ℝ)).upperHemicontinuousAt (K v)
    (Ioi L \ {μ}) (hOpen.mem_nhdsSet.mpr hKL)
  have hK : Continuous K := continuous_const.add continuous_id.matrix_diagonal
  exact ⟨L, hLμ, ((hK.continuousAt (x := v)).eventually hNear).mono
    fun _ hu => subset_of_mem_nhdsSet hu⟩

open scoped Matrix.Norms.Elementwise in
private lemma oep_fermiProjector_complexify_riesz [DecidableEq S] (H : Matrix S S ℝ)
    (hH : H.IsHermitian) (μ L : ℝ) (hLμ : L < μ)
    (hSafe : spectrum ℝ H ⊆ Ioi L \ {μ}) :
    let c : ℂ := ((L + μ) / 2 : ℝ)
    let R := (μ - L) / 2
    oepComplexify H ∈ wannierResolventCircleDomain c R ∧
      oepComplexify (oepFermiProjector μ H) = wannierRieszProjector c R (oepComplexify H) := by
  classical
  dsimp only
  let c : ℂ := ((L + μ) / 2 : ℝ)
  let R := (μ - L) / 2
  have hR : 0 < R := half_pos (sub_pos.mpr hLμ)
  have hJ : (oepComplexify H).IsHermitian := by
    change star (oepComplexify H) = oepComplexify H
    rw [← map_star, show star H = H from hH.eq]
  have hBounds (k : S) :
      (hJ.eigenvalues k : ℂ) ∉ sphere c R ∧
        ((hJ.eigenvalues k : ℂ) ∈ ball c R ↔ hJ.eigenvalues k < μ) := by
    have hIn : hJ.eigenvalues k ∈ spectrum ℝ H :=
      AlgHom.spectrum_apply_subset (R := ℝ) oepComplexify.toAlgHom H (hJ.eigenvalues_mem_spectrum_real k)
    have hs := hSafe hIn
    exact wannier_fermi_cut_spectral_circle L μ _ hs.1 hs.2
  have hRiesz := wannier_riesz_projector_of_hermitian (oepComplexify H) hJ c hR
    (fun k => (hBounds k).1)
  refine ⟨hRiesz.1, ?_⟩
  have hCont : Continuous (oepComplexify : Matrix S S ℝ → Matrix S S ℂ) :=
    continuous_matrix fun x y => Complex.continuous_ofReal.comp (continuous_apply_apply x y)
  let χ (e : ℝ) : ℝ := if e < μ then 1 else 0
  have hχ : ContinuousOn χ (spectrum ℝ H) := by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  change oepComplexify (cfc χ H) = _
  rw [StarAlgHom.map_cfc oepComplexify χ H hχ hCont hH.isSelfAdjoint hJ.isSelfAdjoint,
    hJ.cfc_eq, Matrix.IsHermitian.cfc, hRiesz.2]
  congr 1
  apply congrArg Matrix.diagonal
  funext k
  change ((χ (hJ.eigenvalues k) : ℝ) : ℂ) =
    if (hJ.eigenvalues k : ℂ) ∈ ball c R then 1 else 0
  rw [(hBounds k).2]
  by_cases hk : hJ.eigenvalues k < μ <;> simp [χ, hk]


open scoped Matrix.Norms.Elementwise in
/-- A gap at the reference potential makes every entry of the explicit occupied
projector twice continuously differentiable there. -/
theorem oep_fermiProjector_contDiffAt [DecidableEq S] (H₀ : Matrix S S ℝ)
    (hSym : ∀ x y, H₀ x y = H₀ y x) (v : S → ℝ) (μ : ℝ)
    (hGap : μ ∉ spectrum ℝ (H₀ + Matrix.diagonal v)) :
    ∀ x y, ContDiffAt ℝ 2 (fun u : S → ℝ => oepFermiProjector μ (H₀ + Matrix.diagonal u) x y) v := by
  intro x y
  obtain ⟨L, hLμ, hNear⟩ := oep_spectrum_eventually_in_cut H₀ v μ hGap
  let c : ℂ := ((L + μ) / 2 : ℝ)
  let R := (μ - L) / 2
  let K (u : S → ℝ) := H₀ + Matrix.diagonal u
  let J (u : S → ℝ) := oepComplexify (K u)
  have hR : 0 < R := half_pos (sub_pos.mpr hLμ)
  have hJdiff : ContDiff ℝ 2 J := by
    refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
    change ContDiff ℝ 2 (fun u : S → ℝ => ((H₀ + Matrix.diagonal u) a b : ℂ))
    have hd : ContDiff ℝ 2 (fun u : S → ℝ => (H₀ + Matrix.diagonal u) a b) := by
      by_cases hab : a = b
      · simpa [Matrix.diagonal_apply, hab] using
          (contDiff_const (c := H₀ a b)).add
            (contDiff_pi.mp (contDiff_id : ContDiff ℝ 2 (id : (S → ℝ) → S → ℝ)) a)
      · simpa [Matrix.diagonal_apply, hab] using
          (contDiff_const (c := H₀ a b) : ContDiff ℝ 2 (fun _ : S → ℝ => H₀ a b))
    exact Complex.ofRealCLM.contDiff.comp hd
  obtain ⟨hOpen, hReg⟩ := wannier_riesz_projector_regular (ι := S) c hR
  have hData (u : S → ℝ) (hu : spectrum ℝ (K u) ⊆ Ioi L \ {μ}) :=
    oep_fermiProjector_complexify_riesz (K u) (oep_affine_isHermitian H₀ hSym u) μ L hLμ hu
  have hvDom : J v ∈ wannierResolventCircleDomain c R := (hData v hNear.self_of_nhds).1
  have hProj : ContDiffAt ℝ 2 (wannierRieszProjector (ι := S) c R) (J v) :=
    ((hReg.contDiffAt (hOpen.mem_nhds hvDom)).restrict_scalars ℝ)
  have hProjJ := hProj.comp v hJdiff.contDiffAt
  have hEntry : ContDiffAt ℝ 2 (fun u => (wannierRieszProjector c R (J u) x y).re) v :=
    Complex.reCLM.contDiff.contDiffAt.comp v (contDiffAt_pi.mp (contDiffAt_pi.mp hProjJ x) y)
  apply hEntry.congr_of_eventuallyEq
  filter_upwards [hNear] with u hu
  have he := congrArg (fun M : Matrix S S ℂ => (M x y).re) (hData u hu).2
  simpa only [oepComplexify_apply, Complex.ofReal_re] using he

private lemma oep_fermiProjector_properties [DecidableEq S]
    (H : Matrix S S ℝ) (hH : H.IsHermitian) (μ : ℝ) :
    let P := oepFermiProjector μ H
    Pᵀ = P ∧ P * P = P ∧ H * P = P * H := by
  let χ (e : ℝ) : ℝ := if e < μ then 1 else 0
  have hχ : ContinuousOn χ (spectrum ℝ H) := by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  change (cfc χ H)ᵀ = cfc χ H ∧ cfc χ H * cfc χ H = cfc χ H ∧
    H * cfc χ H = cfc χ H * H
  refine ⟨?_, ?_, ?_⟩
  · have h := cfc_predicate (p := IsSelfAdjoint) χ H
    ext x y
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix S S ℝ => M x y) h
  · rw [← cfc_mul χ χ H hχ hχ]
    apply cfc_congr
    intro e _
    by_cases he : e < μ <;> simp [χ, he]
  · have h := (cfc_commute_cfc (id : ℝ → ℝ) χ H).eq
    rwa [cfc_id ℝ H hH.isSelfAdjoint] at h

private lemma oep_fermiProjector_mulVec_eigenvector [DecidableEq S]
    (H : Matrix S S ℝ) (hH : H.IsHermitian) (μ e : ℝ) (f : S → ℝ)
    (hEig : H *ᵥ f = e • f) :
    oepFermiProjector μ H *ᵥ f = (if e < μ then (1 : ℝ) else 0) • f := by
  let V : Matrix S S ℝ := hH.eigenvectorUnitary
  let z := star V *ᵥ f
  let χ (a : ℝ) : ℝ := if a < μ then 1 else 0
  have hV : star V * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hV' : V * star V = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hf : V *ᵥ z = f := by rw [show z = star V *ᵥ f from rfl, mulVec_mulVec, hV', one_mulVec]
  have hDiag : Matrix.diagonal hH.eigenvalues *ᵥ z = e • z := by
    have h := congrArg (fun g => star V *ᵥ g) hEig
    rw [hH.spectral_theorem] at h
    change star V *ᵥ ((V * Matrix.diagonal hH.eigenvalues * star V) *ᵥ f) =
      star V *ᵥ (e • f) at h
    simp only [← mulVec_mulVec, mulVec_smul] at h
    rwa [mulVec_mulVec (Matrix.diagonal hH.eigenvalues *ᵥ z) (star V) V, hV, one_mulVec] at h
  have hd (k : S) : (hH.eigenvalues k - e) * z k = 0 := by
    have hk := congrFun hDiag k
    rw [mulVec_diagonal] at hk
    change hH.eigenvalues k * z k = e * z k at hk
    linear_combination hk
  have hχ : Matrix.diagonal (fun k => χ (hH.eigenvalues k)) *ᵥ z = χ e • z := by
    ext k
    rw [mulVec_diagonal]
    change χ (hH.eigenvalues k) * z k = χ e * z k
    rcases mul_eq_zero.mp (hd k) with hk | hk
    · rw [sub_eq_zero.mp hk]
    · rw [hk, mul_zero, mul_zero]
  change cfc χ H *ᵥ f = χ e • f
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  simp only [← mulVec_mulVec]
  change V *ᵥ (Matrix.diagonal (fun k => χ (hH.eigenvalues k)) *ᵥ z) = _
  rw [hχ, mulVec_smul, hf]

private lemma oep_mul_outer_sum {I : Type*} [Fintype I]
    (M : Matrix S S ℝ) (q : I → S → ℝ) (x y : S) :
    (M * Matrix.of (oepDensityMatrix q)) x y =
      ∑ i, (M *ᵥ q i) x * q i y := by
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    oepDensityMatrix, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


/-- A local minimum of the explicit exchange-only Fermi-projector energy gives
the finite-lattice OEP equation, including degeneracies within either cluster. -/
theorem oep_equation_of_fermiProjector [DecidableEq S] [DecidableEq O]
    (H₀ U : Matrix S S ℝ) (hSym : ∀ x y, H₀ x y = H₀ y x)
    (hUSym : ∀ x y, U x y = U y x) (v : S → ℝ) (μ : ℝ)
    (φ : O → S → ℝ) (ψ : A → S → ℝ) (εocc : O → ℝ) (εvirt : A → ℝ)
    (hOcc : ∀ i x, (∑ y, H₀ x y * φ i y) + v x * φ i x = εocc i * φ i x)
    (hVirt : ∀ a x, (∑ y, H₀ x y * ψ a y) + v x * ψ a x = εvirt a * ψ a x)
    (hOrtho : ∀ i j, ∑ x, φ i x * φ j x = if i = j then 1 else 0)
    (hComplete : ∀ x y, (∑ i, φ i x * φ i y) + (∑ a, ψ a x * ψ a y) =
      if x = y then 1 else 0)
    (hOccCut : ∀ i, εocc i < μ) (hVirtCut : ∀ a, μ < εvirt a)
    (hMin : IsLocalMin
      (fun u => oepProjectorEnergy H₀ U (oepFermiProjector μ (H₀ + Matrix.diagonal u))) v) :
    ∀ x, ∑ y, oepKernel (fun i a z => φ i z * ψ a z) εocc εvirt x y * v y =
      oepExchangeSource (fun i a z => φ i z * ψ a z) εocc εvirt (oepHxElement U φ ψ) x := by

  let K (u : S → ℝ) := H₀ + Matrix.diagonal u
  let P (u : S → ℝ) := oepFermiProjector μ (K u)
  have hK_apply (u f : S → ℝ) (x : S) :
      (K u *ᵥ f) x = (∑ y, H₀ x y * f y) + u x * f x := by
    change ((H₀ + Matrix.diagonal u) *ᵥ f) x = _
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal]
    rfl
  have hK (u : S → ℝ) : (K u).IsHermitian := oep_affine_isHermitian H₀ hSym u
  have hGap : μ ∉ spectrum ℝ (K v) := by
    rw [(hK v).spectrum_real_eq_range_eigenvalues]
    rintro ⟨k, hk⟩
    let f : S → ℝ := (hK v).eigenvectorBasis k
    have hf : K v *ᵥ f = μ • f := hk ▸ (hK v).mulVec_eigenvectorBasis k
    have hfForm (x : S) : (∑ y, H₀ x y * f y) + v x * f x = μ * f x :=
      (hK_apply v f x).symm.trans (congrFun hf x)
    have ho (i : O) : ∑ x, φ i x * f x = 0 := by
      simpa only [mul_comm (φ i _)] using
        oep_orbital_orthogonal H₀ hSym v (φ i) f (εocc i) μ (hOcc i) hfForm
          (sub_ne_zero.mpr (hOccCut i).ne)
    have hv (a : A) : ∑ x, ψ a x * f x = 0 := by
      simpa only [mul_comm (ψ a _)] using
        oep_orbital_orthogonal H₀ hSym v (ψ a) f (εvirt a) μ (hVirt a) hfForm
          (sub_ne_zero.mpr (hVirtCut a).ne.symm)
    have hz : ∑ x, f x * f x = 0 := by
      simpa only [ho, hv, zero_mul, Finset.sum_const_zero, add_zero] using
        oep_pairing_resolve φ ψ hComplete f f
    have hf0 : f = 0 := by
      funext x
      have hle := Finset.single_le_sum (fun (y : S) _ => mul_self_nonneg (f y))
        (Finset.mem_univ x)
      rw [hz] at hle
      exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
    exact (WithLp.ofLp_eq_zero 2).ne.2 ((hK v).eigenvectorBasis.orthonormal.ne_zero k) hf0
  have hPφ (i : O) : P v *ᵥ φ i = φ i := by
    have he : K v *ᵥ φ i = εocc i • φ i :=
      funext fun x => (hK_apply v (φ i) x).trans (hOcc i x)
    simpa only [if_pos (hOccCut i), one_smul] using
      oep_fermiProjector_mulVec_eigenvector (K v) (hK v) μ (εocc i) (φ i) he
  have hPψ (a : A) : P v *ᵥ ψ a = 0 := by
    have he : K v *ᵥ ψ a = εvirt a • ψ a :=
      funext fun x => (hK_apply v (ψ a) x).trans (hVirt a x)
    simpa only [if_neg (not_lt_of_gt (hVirtCut a)), zero_smul] using
      oep_fermiProjector_mulVec_eigenvector (K v) (hK v) μ (εvirt a) (ψ a) he
  let B := Matrix.of (oepDensityMatrix φ)
  let C := Matrix.of (oepDensityMatrix ψ)
  have hBC : B + C = 1 := by
    ext x y
    simpa only [Matrix.add_apply, Matrix.one_apply, B, C, Matrix.of_apply, oepDensityMatrix]
      using hComplete x y
  have hPB : P v * B = B := by
    ext x y
    change (P v * Matrix.of (oepDensityMatrix φ)) x y = oepDensityMatrix φ x y
    rw [oep_mul_outer_sum]
    simp only [hPφ, oepDensityMatrix]
  have hPC : P v * C = 0 := by
    ext x y
    change (P v * Matrix.of (oepDensityMatrix ψ)) x y = 0
    rw [oep_mul_outer_sum]
    simp only [hPψ, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have hBase : P v = B := by
    calc
      P v = P v * (B + C) := by rw [hBC, mul_one]
      _ = B := by rw [mul_add, hPB, hPC, add_zero]
  let D (w : S → ℝ) := Matrix.of fun x y => deriv (fun t : ℝ => P (v + t • w) x y) 0
  refine oep_equation_of_occupied_projector H₀ U hSym hUSym v φ ψ εocc εvirt
    hOcc hVirt hOrtho hComplete (fun i a => (hOccCut i).trans (hVirtCut a)) P D
    hBase ?_ ?_ hMin
  · intro w
    refine Filter.Eventually.of_forall fun t => ?_
    have hAff : K (v + t • w) = K v + t • Matrix.diagonal w := by
      change H₀ + Matrix.diagonal (v + t • w) = H₀ + Matrix.diagonal v + t • Matrix.diagonal w
      simp only [add_assoc, ← diagonal_smul, diagonal_add]
      rfl
    change (P (v + t • w))ᵀ = P (v + t • w) ∧
      P (v + t • w) * P (v + t • w) = P (v + t • w) ∧
      (K v + t • Matrix.diagonal w) * P (v + t • w) = P (v + t • w) * (K v + t • Matrix.diagonal w)
    rw [← hAff]
    exact oep_fermiProjector_properties (K (v + t • w)) (hK _) μ
  · intro w x y
    have hLine : ContDiff ℝ 2 (fun t : ℝ => v + t • w) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hP := oep_fermiProjector_contDiffAt H₀ hSym v μ hGap x y
    have hZero : v + (0 : ℝ) • w = v := by simp
    have hV : ContDiffAt ℝ 2 (fun u => P u x y) (v + (0 : ℝ) • w) := by
      rw [hZero]
      exact hP
    have hComp : ContDiffAt ℝ 2 ((fun u : S → ℝ => P u x y) ∘
        fun t : ℝ => v + t • w) 0 := hV.comp 0 hLine.contDiffAt
    exact (hComp.differentiableAt (by norm_num)).hasDerivAt


end Coelestis.DFT
