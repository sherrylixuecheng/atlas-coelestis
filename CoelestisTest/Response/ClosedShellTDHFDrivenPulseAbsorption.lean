import Coelestis.Response.ClosedShellTDHFDrivenPulseAbsorption
import CoelestisTest.Response.ClosedShellTDHFRetardedResponse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # RS-09 · Energy absorbed from a cyclic sine pulse

With zero ERIs, a single transition of gap two and unit probe, the pulse
sin(2t) on [0, π/2] produces quadratic electronic work π²/4 along the
actual driven projector. The cubic error is uniform for weak real coupling.
-/

set_option autoImplicit false

open Matrix WithLp Coelestis.Response Coelestis.MeanField
open scoped Matrix MatrixOrder Matrix.Norms.Operator

namespace CoelestisTest.Response

open private eps eri probe hA hB from CoelestisTest.Response.ClosedShellTDHFRetardedResponse

private abbrev Orbital := Unit ⊕ Unit
private abbrev Mode := Unit × Unit
private abbrev Mat := Matrix Orbital Orbital ℂ
private noncomputable def bare : Mat := diagonal (fun i => (eps i : ℂ))
private noncomputable def a (t : ℝ) := Real.sin (2 * t)
private noncomputable def da (t : ℝ) := 2 * Real.cos (2 * t)
private noncomputable def T : ℝ := Real.pi / 2

private theorem hAngle : 2 * T = Real.pi := by unfold T; ring

private theorem cosine_quadrature : (∫ t in (0 : ℝ)..T, Real.cos (2 * t) * a t) = 0 := by
  calc
    _ = (2 : ℝ)⁻¹ • ∫ s in 2 * (0 : ℝ)..2 * T, Real.sin s * Real.cos s := by
      simpa only [a, mul_comm] using
        intervalIntegral.integral_comp_mul_left (f := fun s : ℝ => Real.sin s * Real.cos s)
          (a := (0 : ℝ)) (b := T) (c := (2 : ℝ)) (by norm_num)
    _ = _ := by
      rw [mul_zero, hAngle, integral_sin_mul_cos₁]
      simp [Real.sin_pi]

private theorem sine_quadrature : (∫ t in (0 : ℝ)..T, Real.sin (2 * t) * a t) = Real.pi / 4 := by
  calc
    _ = (2 : ℝ)⁻¹ • ∫ s in 2 * (0 : ℝ)..2 * T, Real.sin s ^ 2 := by
      simp only [a, ← pow_two]
      exact intervalIntegral.integral_comp_mul_left (f := fun s : ℝ => Real.sin s ^ 2)
        (a := (0 : ℝ)) (b := T) (c := (2 : ℝ)) (by norm_num)
    _ = _ := by
      rw [mul_zero, hAngle, integral_sin_sq]
      simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_zero, zero_add, smul_eq_mul]
      ring

private theorem mode_data
    (hS : (closedShellTDHFBlockA eps eri - closedShellTDHFBlockB eri).PosDef)
    (hP : (closedShellTDHFBlockA eps eri + closedShellTDHFBlockB eri).PosDef) :
    let A := closedShellTDHFBlockA eps eri
    let B := closedShellTDHFBlockB eri
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix Mode Mode ℝ := hC.eigenvectorUnitary
    let ν i := Real.sqrt (hC.eigenvalues i)
    let d := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ voBlock probe)
    ν ((), ()) = 2 ∧ (d ((), ())) ^ 2 = 2 := by
  dsimp only
  let A := closedShellTDHFBlockA eps eri
  let B := closedShellTDHFBlockB eri
  let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
  let U : Matrix Mode Mode ℝ := hC.eigenvectorUnitary
  let J := CFC.sqrt (A - B)
  let b := voBlock probe
  let q := J *ᵥ b
  let d := Uᵀ *ᵥ q
  change Real.sqrt (hC.eigenvalues ((), ())) = 2 ∧ (d ((), ())) ^ 2 = 2
  have hB0 : B = 0 := hB
  have hA2 : A = (2 : ℝ) • (1 : Matrix Mode Mode ℝ) := by
    have hAd : A = diagonal (fun _ => 2) := hA
    rw [hAd]
    ext p q
    rcases p with ⟨p₁, p₂⟩
    rcases q with ⟨q₁, q₂⟩
    cases p₁; cases p₂; cases q₁; cases q₂
    norm_num [Matrix.one_apply]
  have hJ2 : J * J = A - B :=
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr hS.posSemidef)
  have hScalar : QM.ManyBody.casidaMatrix A B = (4 : ℝ) • (1 : Matrix Mode Mode ℝ) := by
    change J * (A + B) * J = _
    rw [show A + B = (2 : ℝ) • (1 : Matrix Mode Mode ℝ) by simpa only [hB0, add_zero] using hA2,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hJ2, hB0, sub_zero, hA2, smul_smul]
    norm_num
  let w : Mode → ℝ := ⇑(hC.eigenvectorBasis ((), ()))
  have hw : w ≠ 0 := (ofLp_eq_zero 2).ne.2 (hC.eigenvectorBasis.orthonormal.ne_zero ((), ()))
  have hMul : QM.ManyBody.casidaMatrix A B *ᵥ w = (4 : ℝ) • w := by
    rw [hScalar, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hEigen : hC.eigenvalues ((), ()) = 4 := by
    have he := hC.mulVec_eigenvectorBasis ((), ())
    change QM.ManyBody.casidaMatrix A B *ᵥ w = hC.eigenvalues ((), ()) • w at he
    rw [hMul] at he
    exact (smul_left_injective ℝ hw he).symm
  have hUUT : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hC.eigenvectorUnitary
  have hRecover : U *ᵥ d = q := by
    change U *ᵥ (Uᵀ *ᵥ q) = q
    rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
  have hJt : Jᵀ = J :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A - B))).isHermitian.isSymm.eq
  have hb : b = fun _ => 1 := by
    funext i
    rcases i with ⟨p, q⟩
    cases p; cases q
    simp [b, voBlock, probe]
  refine ⟨by rw [hEigen]; norm_num, ?_⟩
  calc
    (d ((), ())) ^ 2 = d ⬝ᵥ d := by
      rw [dotProduct, Fintype.sum_subsingleton _ (((), ()) : Mode), pow_two]
    _ = q ⬝ᵥ (U *ᵥ d) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      exact dotProduct_comm _ _
    _ = q ⬝ᵥ q := by rw [hRecover]
    _ = (b ᵥ* J) ⬝ᵥ (J *ᵥ b) := by
      change (J *ᵥ b) ⬝ᵥ (J *ᵥ b) = _
      rw [← Matrix.mulVec_transpose, hJt]
    _ = b ⬝ᵥ ((A - B) *ᵥ b) := by rw [← dotProduct_mulVec, Matrix.mulVec_mulVec, hJ2]
    _ = 2 := by
      rw [hB0, sub_zero, hA2, Matrix.smul_mulVec, Matrix.one_mulVec, hb]
      rw [dotProduct, Fintype.sum_subsingleton _ (((), ()) : Mode)]
      norm_num [Pi.smul_apply, smul_eq_mul]

example :
    let P := (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 0 : Mat)
    let G := fun p q r s => (eri p q r s : ℂ)
    ∃ D : ℝ → ℝ → Mat,
      (∀ η, D η 0 = P ∧
        ∀ t, HasDerivAt (D η)
          (closedShellTDHFField (bare + η • closedShellTDHFEnvelopePerturbation probe a t)
            eri (D η t)) t) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, |η| ≤ 1 →
        |closedShellEnergy bare G (D η T) - closedShellEnergy bare G P -
          η ^ 2 * (Real.pi ^ 2 / 4)| ≤ C * |η| ^ 3 := by
  dsimp only
  have hHerm : bare.IsHermitian := by
    ext p q
    cases p <;> cases q <;> simp [bare, eps, Matrix.conjTranspose_apply]
  have hERI : IsRealERI eri := fun _ _ _ _ => ⟨rfl, rfl⟩
  have hProbe : probe.IsSymm := by
    ext p q
    cases p <;> cases q <;> simp [probe, Matrix.transpose_apply]
  have hF : closedShellFock bare (fun p q r s => (eri p q r s : ℂ))
      (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 0) = diagonal (fun i => (eps i : ℂ)) := by
    ext p q
    simp [bare, eri, closedShellFock, closedShellTwoElectron]
  have hS : (closedShellTDHFBlockA eps eri - closedShellTDHFBlockB eri).PosDef := by
    rw [hA, hB, sub_zero, Matrix.posDef_diagonal_iff]
    intro i
    norm_num
  have hP : (closedShellTDHFBlockA eps eri + closedShellTDHFBlockB eri).PosDef := by
    rw [hA, hB, add_zero, Matrix.posDef_diagonal_iff]
    intro i
    norm_num
  have haDeriv (t : ℝ) : HasDerivAt a (da t) t := by
    have hLin : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact ((Real.hasDerivAt_sin (2 * t)).comp t hLin).congr_deriv (mul_comm _ _)
  have hda : Continuous da := by unfold da; fun_prop
  have hT : 0 ≤ T := by unfold T; positivity
  have ha0 : a 0 = 0 := by simp [a]
  have haT : a T = 0 := by simp [a, hAngle, Real.sin_pi]
  have hMain := closedShellTDHF_driven_pulse_absorption bare eri eps probe a da T
    hHerm hERI hProbe haDeriv hda hT ha0 haT hF hS hP
  dsimp only at hMain
  obtain ⟨D, hActual, _, C, hC, hError⟩ := hMain
  let hMode := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
  let U : Matrix Mode Mode ℝ := hMode.eigenvectorUnitary
  let ν (i : Mode) := Real.sqrt (hMode.eigenvalues i)
  let d := Uᵀ *ᵥ (CFC.sqrt (closedShellTDHFBlockA eps eri - closedShellTDHFBlockB eri) *ᵥ voBlock probe)
  have hData : ν ((), ()) = 2 ∧ (d ((), ())) ^ 2 = 2 := mode_data hS hP
  have hKnown : rpaPulseAbsorption ν d a T = Real.pi ^ 2 / 4 := by
    unfold rpaPulseAbsorption
    rw [Fintype.sum_subsingleton _ (((), ()) : Mode), hData.1, hData.2,
      cosine_quadrature, sine_quadrature]
    ring
  refine ⟨D, fun η => ⟨(hActual η).1, fun t => ((hActual η).2.1 t).1⟩, C, hC, ?_⟩
  intro η hη
  rw [← hKnown]
  exact hError η hη

end CoelestisTest.Response
