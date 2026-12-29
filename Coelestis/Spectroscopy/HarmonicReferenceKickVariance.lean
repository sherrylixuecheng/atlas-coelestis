import Coelestis.Spectroscopy.HarmonicReferenceFiniteMomentumSum
import Coelestis.QuantumDynamics.WignerWeyl

/-!
# SP-06 · Statewise variance of the oscillator's finite-wave-number response

The symmetric native Schwartz oscillator core and the canonical commutator
give the virial identity in each native Hermite state. Conjugation by the
positive phase exp(i q x) then identifies the centered energy-transfer
operator with (ℏq/m) times native momentum. Parseval gives the actual
fixed-reference transition variance ℏ²q² Eₙ/m. The normalized signed first
moment gives the uncentered second moment.

The reference is a single prepared eigenstate. All transition lines of the
one-dimensional continuum oscillator contribute, including signed downward
energy changes before squaring. The nonnegative second-moment series are
absolutely summable. This is a wave number q and momentum transfer ℏq.

Catalogue id: SP-06. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open QuantumMechanics QuantumMechanics.OneDimension Constants MeasureTheory SchwartzMap

namespace Coelestis.Spectroscopy

open InnerProductSpace

private theorem variance_momentum_position (ψ : 𝓢(ℝ, ℂ)) :
    momentumOperatorSchwartz (positionOperatorSchwartz ψ) =
      positionOperatorSchwartz (momentumOperatorSchwartz ψ) -
        (Complex.I * (ℏ : ℝ)) • ψ := by
  have hX : QuantumDynamics.posOpS = positionOperatorSchwartz := by
    refine ContinuousLinearMap.ext fun f => SchwartzMap.ext fun x => ?_
    rw [QuantumDynamics.posOpS_apply, positionOperatorSchwartz_apply]
  have hP : QuantumDynamics.momOpS (ℏ : ℝ) = momentumOperatorSchwartz := by
    refine ContinuousLinearMap.ext fun f => SchwartzMap.ext fun x => ?_
    simp only [QuantumDynamics.momOpS, momentumOperatorSchwartz_apply,
      ContinuousLinearMap.smul_apply, SchwartzMap.smul_apply,
      SchwartzMap.derivCLM_apply, smul_eq_mul, neg_mul]
  have h := congrArg (fun A : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) => A ψ)
    (QuantumDynamics.posOpS_momOpS_commutator (ℏ : ℝ))
  rw [hX, hP] at h
  change positionOperatorSchwartz (momentumOperatorSchwartz ψ) -
    momentumOperatorSchwartz (positionOperatorSchwartz ψ) = (Complex.I * (ℏ : ℝ)) • ψ at h
  rw [← h]
  abel

private theorem variance_core_virial_commutator (Q : HarmonicOscillator) (v : 𝓢(ℝ, ℂ)) :
    let X := positionOperatorSchwartz
    let P := momentumOperatorSchwartz
    let H := harmonicReferenceCoreHamiltonian Q
    let a : ℂ := (((1 : ℝ) / (2 * Q.m)) : ℂ)
    let b : ℂ := ((Q.m * Q.ω ^ 2 / 2 : ℝ) : ℂ)
    let c := Complex.I * (ℏ : ℝ)
    H (X (P v)) - X (P (H v)) =
      (-(2 * c)) • (a • P (P v)) + (2 * c) • (b • X (X v)) := by
  dsimp only
  let X := positionOperatorSchwartz
  let P := momentumOperatorSchwartz
  let H := harmonicReferenceCoreHamiltonian Q
  let D (f : 𝓢(ℝ, ℂ)) := X (P f)
  let a : ℂ := (((1 : ℝ) / (2 * Q.m)) : ℂ)
  let b : ℂ := ((Q.m * Q.ω ^ 2 / 2 : ℝ) : ℂ)
  let c := Complex.I * (ℏ : ℝ)
  change H (D v) - D (H v) = (-(2 * c)) • (a • P (P v)) + (2 * c) • (b • X (X v))
  have hPX (f : 𝓢(ℝ, ℂ)) : P (X f) = X (P f) - c • f := variance_momentum_position f
  have hH (f : 𝓢(ℝ, ℂ)) : H f = a • P (P f) + b • X (X f) := rfl
  have hPP : P (P (D v)) - D (P (P v)) = (-(2 * c)) • P (P v) := by
    change P (P (X (P v))) - X (P (P (P v))) = _
    rw [hPX (P v), map_sub, map_smul, hPX (P (P v))]
    simp only [neg_smul, two_mul, add_smul]
    abel
  have hXX : X (X (D v)) - D (X (X v)) = (2 * c) • X (X v) := by
    change X (X (X (P v))) - X (P (X (X v))) = _
    rw [hPX (X v), hPX v]
    simp only [map_sub, map_smul, two_mul, add_smul]
    abel
  calc
    _ = a • (P (P (D v)) - D (P (P v))) +
        b • (X (X (D v)) - D (X (X v))) := by
      rw [hH (D v), hH v]
      simp only [D, map_add, map_smul, smul_sub]
      abel
    _ = _ := by rw [hPP, hXX]; simp only [smul_smul, mul_comm]

/-- In a prepared native oscillator eigenstate, the exact momentum quadratic
expectation equals mass times the full eigenenergy. -/
theorem harmonic_reference_momentum_virial (Q : HarmonicOscillator) (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : (ψ : ℝ → ℂ) = Q.eigenfunction n) :
    ‖OneDimension.HilbertSpace.schwartzIncl (momentumOperatorSchwartz ψ)‖ ^ 2 =
      Q.m * Q.eigenValue n := by
  let J := OneDimension.HilbertSpace.schwartzIncl
  let X := positionOperatorSchwartz
  let P := momentumOperatorSchwartz
  let H := harmonicReferenceCoreHamiltonian Q
  let D (f : 𝓢(ℝ, ℂ)) := X (P f)
  let a : ℝ := 1 / (2 * Q.m)
  let b : ℝ := Q.m * Q.ω ^ 2 / 2
  have haCast : (a : ℂ) = 1 / (2 * (Q.m : ℂ)) := by
    simp only [a, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
  let c := Complex.I * (ℏ : ℝ)
  let T := (a : ℂ) • P (P ψ)
  let V := (b : ℂ) • X (X ψ)
  let eT := inner ℂ (J ψ) (J T)
  let eV := inner ℂ (J ψ) (J V)
  have hCore := harmonic_reference_core_realization Q
  obtain ⟨φ, hφ, hInc, hEig⟩ := hCore.2.2 n
  have hEq : φ = ψ := SchwartzMap.ext fun x => congrFun (hφ.trans hψ.symm) x
  rw [hEq] at hInc hEig
  have hE : H ψ = (Q.eigenValue n : ℂ) • ψ := hEig
  have hNorm : inner ℂ (J ψ) (J ψ) = 1 := by
    change inner ℂ (OneDimension.HilbertSpace.schwartzIncl ψ)
      (OneDimension.HilbertSpace.schwartzIncl ψ) = 1
    rw [hInc]
    exact Q.eigenfunction_normalized n
  have hSym : inner ℂ (J ψ) (J (H (D ψ))) = inner ℂ (J (H ψ)) (J (D ψ)) :=
    (hCore.2.1 ψ (D ψ)).symm
  have hZero : inner ℂ (J ψ) (J (H (D ψ) - D (H ψ))) = 0 := by
    rw [map_sub, inner_sub_right, hSym, hE]
    simp only [D, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, sub_self]
  have hComm : H (D ψ) - D (H ψ) = (-(2 * c)) • T + (2 * c) • V := by
    simpa only [H, D, X, P, c, T, V, b, haCast, Complex.ofReal_one] using
      variance_core_virial_commutator Q ψ
  have hBal : (-(2 * c)) * eT + 2 * c * eV = 0 := by
    rw [hComm] at hZero
    simpa only [map_add, map_smul, inner_add_right, inner_smul_right, eT, eV] using hZero
  have hc : 2 * c ≠ 0 := mul_ne_zero two_ne_zero
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ℏ_pos.ne'))
  have hTV : eT = eV := by
    have hMul : (2 * c) * (eT - eV) = 0 := by linear_combination -hBal
    exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hc)
  have hSum : eT + eV = (Q.eigenValue n : ℂ) := by
    have hHV : H ψ = T + V := by
      simp only [H, T, V, X, P, b, harmonicReferenceCoreHamiltonian, add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, haCast, Complex.ofReal_one]
    calc
      eT + eV = inner ℂ (J ψ) (J (H ψ)) := by
        rw [hHV, map_add, inner_add_right] <;> rfl
      _ = _ := by rw [hE, map_smul, inner_smul_right, hNorm, mul_one]
  have hSquare : eT.re = a * ‖J (P ψ)‖ ^ 2 := by
    have hP : inner ℂ (J (P ψ)) (J (P ψ)) = inner ℂ (J ψ) (J (P (P ψ))) :=
      momentumOperatorUnbounded_isSymmetric ψ (P ψ)
    change (inner ℂ (J ψ) (J ((a : ℂ) • P (P ψ)))).re = _
    rw [map_smul, inner_smul_right, ← hP, inner_self_eq_norm_sq_to_K]
    have hCast : (a : ℂ) * ((‖J (P ψ)‖ : ℝ) : ℂ) ^ 2 =
        ((a * ‖J (P ψ)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    change ((a : ℂ) * ((‖J (P ψ)‖ : ℝ) : ℂ) ^ 2).re = _
    rw [hCast, Complex.ofReal_re]
  have hReal := congrArg Complex.re hSum
  rw [Complex.add_re, ← hTV, hSquare, Complex.ofReal_re] at hReal
  dsimp only [a] at hReal
  field_simp [Q.m_ne_zero] at hReal
  change ‖J (P ψ)‖ ^ 2 = Q.m * Q.eigenValue n
  linarith

/-- The centered second moment of the actual native spectral line weights, centered at
their known finite-q recoil mean. -/
theorem harmonic_reference_kick_variance (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) :
    HasSum (fun k => (Q.eigenValue k - Q.eigenValue n - ((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m))) ^ 2 *
      harmonicReferenceKickProbability Q q n k) ((ℏ : ℝ) ^ 2 * q ^ 2 * Q.eigenValue n / Q.m) := by
  let J := OneDimension.HilbertSpace.schwartzIncl
  let H := harmonicReferenceCoreHamiltonian Q
  let K := harmonicReferenceSchwartzKick q
  let A := harmonicReferenceKickFormFactor Q q n
  let a := (ℏ : ℝ) * q / Q.m
  let R := (ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)
  let E := Q.eigenValue n
  let b₀ (k : ℕ) : OneDimension.HilbertSpace := OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS k)
  have hDense : ⊤ ≤ (Submodule.span ℂ (Set.range b₀)).topologicalClosure :=
    (harmonic_kick_native_completeness Q).ge
  let b := HilbertBasis.mk Q.eigenfunction_orthonormal hDense
  have hb (k : ℕ) : b k = b₀ k := congrFun (HilbertBasis.coe_mk Q.eigenfunction_orthonormal hDense) k
  have hCore := harmonic_reference_core_realization Q
  obtain ⟨ψ, hψ, _, hψH⟩ := hCore.2.2 n
  have hK := harmonic_reference_kick_unitary q
  obtain ⟨U, hU, hUInv⟩ := hK.2
  let v := J (K ψ)
  let h := H (K ψ) - ((E + R : ℝ) : ℂ) • K ψ
  let w := J h
  have hBack : harmonicReferenceSchwartzKick (-q) (K ψ) = ψ := by
    apply OneDimension.HilbertSpace.schwartzIncl_injective
    rw [← hUInv, ← hU, U.symm_apply_apply]
  have hCentered : harmonicReferenceSchwartzKick (-q) h = (a : ℂ) • momentumOperatorSchwartz ψ := by
    change harmonicReferenceSchwartzKick (-q) (H (K ψ) - ((E + R : ℝ) : ℂ) • K ψ) = _
    rw [map_sub, map_smul, harmonic_reference_kick_conjugation Q q ψ, hBack, hψH]
    change (E : ℂ) • ψ + (a : ℂ) • momentumOperatorSchwartz ψ + (R : ℂ) • ψ -
      ((E + R : ℝ) : ℂ) • ψ = (a : ℂ) • momentumOperatorSchwartz ψ
    rw [Complex.ofReal_add, add_smul]
    abel
  have hW : U.symm w = (a : ℂ) • J (momentumOperatorSchwartz ψ) := by
    change U.symm (J h) = _
    rw [hUInv, hCentered, map_smul]
  have hNorm : ‖w‖ ^ 2 = (ℏ : ℝ) ^ 2 * q ^ 2 * E / Q.m := by
    rw [← U.symm.norm_map w, hW, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    change a ^ 2 * ‖OneDimension.HilbertSpace.schwartzIncl (momentumOperatorSchwartz ψ)‖ ^ 2 =
      (ℏ : ℝ) ^ 2 * q ^ 2 * E / Q.m
    rw [harmonic_reference_momentum_virial Q n ψ hψ]
    dsimp [a, E]
    field_simp [Q.m_ne_zero]
    <;> ring
  have hCoeff (k : ℕ) : inner ℂ (b k) v = A k := by
    obtain ⟨φ, hφ, hφInc, _⟩ := hCore.2.2 k
    have hId : b k = J φ := (hb k).trans hφInc.symm
    rw [hId]
    change inner ℂ (OneDimension.HilbertSpace.schwartzIncl φ)
      (OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceSchwartzKick q ψ)) =
      harmonicReferenceKickFormFactor Q q n k
    rw [OneDimension.HilbertSpace.schwartzIncl_inner, harmonicReferenceKickFormFactor]
    apply integral_congr_ae
    filter_upwards with x
    rw [hK.1 ψ x, congrFun hφ x, congrFun hψ x]
  have hHCoeff (k : ℕ) : inner ℂ (b k) (J (H (K ψ))) = (Q.eigenValue k : ℂ) * A k := by
    obtain ⟨φ, _, hφInc, hφH⟩ := hCore.2.2 k
    have hId : b k = J φ := (hb k).trans hφInc.symm
    rw [hId]
    change inner ℂ (J φ) (J (H (K ψ))) = _
    rw [← hCore.2.1 φ (K ψ)]
    change inner ℂ (J (harmonicReferenceCoreHamiltonian Q φ)) v = _
    rw [hφH, map_smul, inner_smul_left, Complex.conj_ofReal, ← hId, hCoeff]
  have hCenteredCoeff (k : ℕ) : inner ℂ (b k) w =
      ((Q.eigenValue k - E - R : ℝ) : ℂ) * A k := by
    change inner ℂ (b k) (J (H (K ψ) - ((E + R : ℝ) : ℂ) • K ψ)) = _
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right, hHCoeff]
    change (Q.eigenValue k : ℂ) * A k - ((E + R : ℝ) : ℂ) * inner ℂ (b k) v = _
    rw [hCoeff]
    push_cast
    ring
  have hTerm (k : ℕ) : ‖inner ℂ (b k) w‖ ^ 2 =
      (Q.eigenValue k - E - R) ^ 2 * harmonicReferenceKickProbability Q q n k := by
    rw [hCenteredCoeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  simpa only [hTerm, hNorm] using b.hasSum_norm_inner_sq w

/-- The actual signed energy transfer has an absolutely summable uncentered second moment. -/
theorem harmonic_reference_kick_second_moment (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) :
    HasSum (fun k => (Q.eigenValue k - Q.eigenValue n) ^ 2 *
      harmonicReferenceKickProbability Q q n k)
        (((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)) ^ 2 + (ℏ : ℝ) ^ 2 * q ^ 2 * Q.eigenValue n / Q.m) ∧
      Summable (fun k => |(Q.eigenValue k - Q.eigenValue n) ^ 2 *
        harmonicReferenceKickProbability Q q n k|) := by
  let R := (ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)
  let W := harmonicReferenceKickProbability Q q n
  let Δ (k : ℕ) := Q.eigenValue k - Q.eigenValue n
  let C := (ℏ : ℝ) ^ 2 * q ^ 2 * Q.eigenValue n / Q.m
  have hVar : HasSum (fun k => (Δ k - R) ^ 2 * W k) C :=
    harmonic_reference_kick_variance Q q n
  have hS : HasSum W 1 ∧ HasSum (fun k => Δ k * W k) R :=
    harmonic_reference_kick_spectral_f_sum Q q n
  have hMixed := (hVar.add (hS.2.mul_left (2 * R))).sub (hS.1.mul_left (R ^ 2))
  rw [show C + 2 * R * R - R ^ 2 * 1 = R ^ 2 + C by ring] at hMixed
  have hRaw : HasSum (fun k => Δ k ^ 2 * W k) (R ^ 2 + C) :=
    hMixed.congr fun k => by simp only [Pi.add_apply, Pi.sub_apply]; ring
  refine ⟨hRaw, ?_⟩
  have hNonneg (k : ℕ) : 0 ≤ Δ k ^ 2 * W k := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  change Summable (fun k : ℕ => |Δ k ^ 2 * W k|)
  exact hRaw.summable.congr fun k => (abs_of_nonneg (hNonneg k)).symm

end Coelestis.Spectroscopy
