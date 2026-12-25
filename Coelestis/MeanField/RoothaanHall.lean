import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# MF-03 · Finite-basis Roothaan–Hall equations

The columns of `C` give the occupied spatial orbitals of a closed shell in a finite
complex atomic-orbital basis. The overlap `S` is positive definite and `Cᴴ S C = 1`.
The Hermitian AO Fock matrix `F` is supplied at this density. The energy hypothesis is
the usual closed-shell differential `dE(C)[D] = 4 Re Tr(Dᴴ F C)` for every AO coefficient
direction `D`. MF-03.3–MF-03.5 below derive it for the closed-shell energy computed
from AO one- and two-electron integrals.

Stationarity means that this differential vanishes on the linearized orthonormality
constraint. Projecting the Euler residual onto the tangent space gives a unique
Hermitian occupied-space multiplier. The spectral theorem then gives a unitary
change of occupied orbitals to real diagonal orbital energies, preserving the AO
density and overlap normalization. The statements do not address SCF convergence,
a minimum, or virtual-orbital energies.
-/

namespace Coelestis.MeanField

open Matrix
open scoped ComplexOrder

variable {ao occ : Type*} [Fintype ao] [Fintype occ] [DecidableEq occ]

/-- First-order stationarity on the constraint `Cᴴ S C = 1`. -/
def roothaanHallStationary (E : Matrix ao occ ℂ → ℝ)
    (S : Matrix ao ao ℂ) (C : Matrix ao occ ℂ) : Prop :=
  ∀ D : Matrix ao occ ℂ, Cᴴ * S * D + Dᴴ * S * C = 0 →
    HasDerivAt (fun t : ℝ => E (C + t • D)) 0 0

/-- **MF-03.1.** Constrained stationarity is equivalent to the occupied Euler equation
with the Hermitian multiplier `Cᴴ F C`. -/
theorem roothaanHall_multipliers (E : Matrix ao occ ℂ → ℝ) (S F : Matrix ao ao ℂ)
    (C : Matrix ao occ ℂ) (hOverlap : S.PosDef) (hFock : F.IsHermitian)
    (hNormalize : Cᴴ * S * C = 1)
    (hDifferential : ∀ D : Matrix ao occ ℂ,
      HasDerivAt (fun t : ℝ => E (C + t • D)) (4 * ((Dᴴ * F * C).trace).re) 0) :
    (Cᴴ * F * C).IsHermitian ∧
      (roothaanHallStationary E S C ↔ F * C = S * C * (Cᴴ * F * C)) := by
  let Λ := Cᴴ * F * C
  have hΛ : Λ.IsHermitian := by
    change Λᴴ = Λ
    simp only [Λ, conjTranspose_mul, conjTranspose_conjTranspose, hFock.eq, Matrix.mul_assoc]
  refine ⟨hΛ, ?_⟩
  constructor
  · intro hStationary
    let R := F * C - S * C * Λ
    have hCR : Cᴴ * R = 0 := by
      dsimp [R]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc Cᴴ F C, ← Matrix.mul_assoc Cᴴ (S * C) Λ,
        ← Matrix.mul_assoc Cᴴ S C, hNormalize, Matrix.one_mul, sub_self]
    let D := R - C * (Cᴴ * S * R)
    have hCD : Cᴴ * S * D = 0 := by
      dsimp [D]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc (Cᴴ * S) C, hNormalize, Matrix.one_mul, sub_self]
    have hDC : Dᴴ * S * C = 0 := by
      simpa only [conjTranspose_mul, conjTranspose_zero, conjTranspose_conjTranspose,
        hOverlap.isHermitian.eq, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hCD
    have hTangent : Cᴴ * S * D + Dᴴ * S * C = 0 := by rw [hCD, hDC, add_zero]
    have hZero := (hDifferential D).unique (hStationary D hTangent)
    have hFC : F * C = R + S * C * Λ := by
      dsimp [R]
      abel
    have hResid : Dᴴ * F * C = Rᴴ * R := by
      rw [Matrix.mul_assoc, hFC, Matrix.mul_add,
        ← Matrix.mul_assoc Dᴴ (S * C) Λ, ← Matrix.mul_assoc Dᴴ S C, hDC, Matrix.zero_mul, add_zero]
      simp only [D, conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_assoc,
        hCR, Matrix.mul_zero, sub_zero]
    rw [hResid] at hZero
    have hTraceRe : (Rᴴ * R).trace.re = 0 :=
      (mul_eq_zero.mp hZero).resolve_left (by norm_num)
    have hTraceSelf : star (Rᴴ * R).trace = (Rᴴ * R).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    have hTraceIm : (Rᴴ * R).trace.im = 0 := by
      have h := congrArg Complex.im hTraceSelf
      rw [Complex.star_def, Complex.conj_im] at h
      linarith
    have hR : R = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp
      (Complex.ext (by simpa using hTraceRe) (by simpa using hTraceIm))
    exact sub_eq_zero.mp hR
  · intro hEuler D hTangent
    let A := Dᴴ * S * C
    have hSkew : Aᴴ = -A := by
      have h : Cᴴ * S * D = -A := eq_neg_of_add_eq_zero_left hTangent
      simpa only [A, conjTranspose_mul, conjTranspose_conjTranspose, hOverlap.isHermitian.eq,
        Matrix.mul_assoc] using h
    have hPure : star (A * Λ).trace = -(A * Λ).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hΛ.eq, hSkew, Matrix.mul_neg,
        trace_neg, trace_mul_comm Λ A]
    have hTraceRe : (A * Λ).trace.re = 0 := by
      have h := congrArg Complex.re hPure
      rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
      linarith
    have hProduct : Dᴴ * F * C = A * Λ := by
      rw [Matrix.mul_assoc, hEuler]
      simp only [A, Λ, Matrix.mul_assoc]
    simpa only [hProduct, hTraceRe, mul_zero] using hDifferential D

/-- **MF-03.2.** Constrained stationarity is equivalent to the generalized eigenproblem
after an occupied unitary rotation preserving the overlap normalization and AO density. -/
theorem roothaanHall_canonical (E : Matrix ao occ ℂ → ℝ) (S F : Matrix ao ao ℂ)
    (C : Matrix ao occ ℂ) (hOverlap : S.PosDef) (hFock : F.IsHermitian)
    (hNormalize : Cᴴ * S * C = 1)
    (hDifferential : ∀ D : Matrix ao occ ℂ,
      HasDerivAt (fun t : ℝ => E (C + t • D)) (4 * ((Dᴴ * F * C).trace).re) 0) :
    roothaanHallStationary E S C ↔
      ∃ (U : Matrix.unitaryGroup occ ℂ) (ε : occ → ℝ),
        let C' := C * (U : Matrix occ occ ℂ)
        C'ᴴ * S * C' = 1 ∧ C' * C'ᴴ = C * Cᴴ ∧
          F * C' = S * C' * Matrix.diagonal (fun i => (ε i : ℂ)) := by
  let Λ := Cᴴ * F * C
  obtain ⟨hΛ, hEuler⟩ := roothaanHall_multipliers E S F C hOverlap hFock hNormalize hDifferential
  constructor
  · intro hStationary
    let U := hΛ.eigenvectorUnitary
    let V : Matrix occ occ ℂ := U
    let Δ := Matrix.diagonal (fun i => (hΛ.eigenvalues i : ℂ))
    have hVU : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
    have hUV : V * Vᴴ = 1 := Unitary.coe_mul_star_self U
    have hDiag : Vᴴ * Λ * V = Δ := by
      have h := hΛ.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at h
      exact h
    have hLV : Λ * V = V * Δ := by
      rw [← hDiag, ← Matrix.mul_assoc V (Vᴴ * Λ) V, ← Matrix.mul_assoc V Vᴴ Λ, hUV, Matrix.one_mul]
    refine ⟨U, hΛ.eigenvalues, ?_, ?_, ?_⟩
    · change (C * V)ᴴ * S * (C * V) = 1
      rw [conjTranspose_mul, Matrix.mul_assoc Vᴴ Cᴴ S,
        Matrix.mul_assoc Vᴴ (Cᴴ * S) (C * V), ← Matrix.mul_assoc (Cᴴ * S) C V,
        hNormalize, Matrix.one_mul, hVU]
    · change (C * V) * (C * V)ᴴ = C * Cᴴ
      rw [conjTranspose_mul, ← Matrix.mul_assoc (C * V) Vᴴ Cᴴ, Matrix.mul_assoc C V Vᴴ,
        hUV, Matrix.mul_one]
    · change F * (C * V) = S * (C * V) * Δ
      rw [← Matrix.mul_assoc F C V, hEuler.mp hStationary,
        Matrix.mul_assoc (S * C) Λ V, hLV]
      simp only [Matrix.mul_assoc]
  · rintro ⟨U, ε, _, _, hCanonical⟩
    let V : Matrix occ occ ℂ := U
    let Δ := Matrix.diagonal (fun i => (ε i : ℂ))
    change F * (C * V) = S * (C * V) * Δ at hCanonical
    have hUV : V * Vᴴ = 1 := Unitary.coe_mul_star_self U
    let Λ' := V * Δ * Vᴴ
    have hRaw : F * C = S * C * Λ' := by
      have h := congrArg (fun M : Matrix ao occ ℂ => M * Vᴴ) hCanonical
      simpa only [Matrix.mul_assoc, hUV, Matrix.mul_one, Λ'] using h
    have hProjected : Λ = Λ' := by
      dsimp [Λ]
      rw [Matrix.mul_assoc, hRaw, ← Matrix.mul_assoc Cᴴ (S * C) Λ',
        ← Matrix.mul_assoc Cᴴ S C, hNormalize, Matrix.one_mul]
    exact hEuler.mpr (hRaw.trans (congrArg ((S * C) * ·) hProjected.symm))

/-! ## MF-03.3–MF-03.5 · The closed-shell energy from AO integrals

Added by Claude Opus 5.5 medium (2026-12-25). The AO two-electron integrals are
`eri p q r s = (pq|rs)` with the pair symmetry `(pq|rs) = (rs|pq)` and the Hermitian
symmetry `conj (pq|rs) = (qp|sr)`. The closed-shell two-electron matrix is
`G(P)_pq = Σ_rs P_rs (2 (pq|sr) − (pr|sq))`, the Fock matrix is `F(P) = h + G(P)` and the
energy is `E(P) = Re Tr((h + F(P)) P)` at the AO density `P = C Cᴴ` (spin-summed density
`2 C Cᴴ`; the conventional factor is absorbed into the coefficients). Pair symmetry makes
`Tr(G(X) Y)` symmetric, so the first variation along `C + tD` is `2 Re Tr(F dP)` with
`dP = D Cᴴ + C Dᴴ`, which equals `4 Re Tr(Dᴴ F C)`. This derives the differential that
MF-03.1 and MF-03.2 assume, and the Roothaan–Hall equations follow self-consistently. -/

/-- Closed-shell two-electron matrix `G(P)_pq = Σ_rs P_rs (2 (pq|sr) − (pr|sq))`. -/
noncomputable def closedShellTwoElectron (eri : ao → ao → ao → ao → ℂ) (P : Matrix ao ao ℂ) :
    Matrix ao ao ℂ :=
  Matrix.of fun p q => ∑ r, ∑ s, P r s * (2 * eri p q s r - eri p r s q)

/-- Closed-shell AO Fock matrix `F(P) = h + G(P)`. -/
noncomputable def closedShellFock (h : Matrix ao ao ℂ) (eri : ao → ao → ao → ao → ℂ)
    (P : Matrix ao ao ℂ) : Matrix ao ao ℂ :=
  h + closedShellTwoElectron eri P

/-- Closed-shell energy `E(P) = Re Tr((h + F(P)) P)`. -/
noncomputable def closedShellEnergy (h : Matrix ao ao ℂ) (eri : ao → ao → ao → ao → ℂ)
    (P : Matrix ao ao ℂ) : ℝ :=
  (((h + closedShellFock h eri P) * P).trace).re

/-- Reversing the order of a fourfold sum. -/
theorem sum_four_reverse {M : Type*} [AddCommMonoid M] (f : ao → ao → ao → ao → M) :
    ∑ p, ∑ q, ∑ r, ∑ s, f p q r s = ∑ p, ∑ q, ∑ r, ∑ s, f s r q p := by
  let e : ao × ao × ao × ao ≃ ao × ao × ao × ao :=
    ⟨fun x => (x.2.2.2, x.2.2.1, x.2.1, x.1), fun x => (x.2.2.2, x.2.2.1, x.2.1, x.1),
      fun _ => rfl, fun _ => rfl⟩
  have h := Fintype.sum_equiv e (fun x => f x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => f x.2.2.2 x.2.2.1 x.2.1 x.1) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using h

/-- Pair symmetry of the integrals makes `Tr(G(X) Y)` symmetric in `X` and `Y`. -/
theorem closedShellTwoElectron_trace_comm (eri : ao → ao → ao → ao → ℂ)
    (hPair : ∀ p q r s, eri p q r s = eri r s p q) (X Y : Matrix ao ao ℂ) :
    (closedShellTwoElectron eri X * Y).trace = (closedShellTwoElectron eri Y * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, closedShellTwoElectron, Matrix.of_apply,
    Finset.sum_mul]
  rw [sum_four_reverse]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hPair s r p q, hPair s q p r]
  ring

/-- The two-electron matrix of a Hermitian density is Hermitian. -/
theorem closedShellTwoElectron_isHermitian (eri : ao → ao → ao → ao → ℂ)
    (hPair : ∀ p q r s, eri p q r s = eri r s p q)
    (hConj : ∀ p q r s, star (eri p q r s) = eri q p s r) {P : Matrix ao ao ℂ}
    (hP : P.IsHermitian) : (closedShellTwoElectron eri P).IsHermitian := by
  change (closedShellTwoElectron eri P)ᴴ = closedShellTwoElectron eri P
  ext p q
  simp only [Matrix.conjTranspose_apply, closedShellTwoElectron, Matrix.of_apply, star_sum,
    star_mul', star_sub, hConj]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hP.apply r s, hPair s q p r]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2]

/-- The closed-shell Fock matrix of a Hermitian density is Hermitian. -/
theorem closedShellFock_isHermitian (h : Matrix ao ao ℂ) (eri : ao → ao → ao → ao → ℂ)
    (hOneBody : h.IsHermitian) (hPair : ∀ p q r s, eri p q r s = eri r s p q)
    (hConj : ∀ p q r s, star (eri p q r s) = eri q p s r) {P : Matrix ao ao ℂ}
    (hP : P.IsHermitian) : (closedShellFock h eri P).IsHermitian :=
  hOneBody.add (closedShellTwoElectron_isHermitian eri hPair hConj hP)

/-- Chain rule for the closed-shell energy along an entrywise differentiable curve. -/
theorem closedShellEnergy_hasDerivAt_of_entries (h : Matrix ao ao ℂ)
    (eri : ao → ao → ao → ao → ℂ) {X : ℝ → Matrix ao ao ℂ} {Y : Matrix ao ao ℂ} {t₀ : ℝ}
    (hX : ∀ i j, HasDerivAt (fun t => X t i j) (Y i j) t₀) :
    HasDerivAt (fun t => closedShellEnergy h eri (X t))
      (((closedShellTwoElectron eri Y * X t₀ +
        (h + closedShellFock h eri (X t₀)) * Y).trace).re) t₀ := by
  have hA : ∀ p q, HasDerivAt (fun t => (h + closedShellFock h eri (X t)) p q)
      (closedShellTwoElectron eri Y p q) t₀ := by
    intro p q
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun r (_ : r ∈ Finset.univ) =>
      HasDerivAt.fun_sum (u := Finset.univ) fun s (_ : s ∈ Finset.univ) =>
        (hX r s).mul_const (2 * eri p q s r - eri p r s q)
    have hc := ((hasDerivAt_const t₀ (h p q)).add
      ((hasDerivAt_const t₀ (h p q)).add hs))
    rw [zero_add, zero_add] at hc
    exact hc
  have hT := HasDerivAt.fun_sum (u := Finset.univ) fun p (_ : p ∈ Finset.univ) =>
    HasDerivAt.fun_sum (u := Finset.univ) fun q (_ : q ∈ Finset.univ) =>
      (hA p q).fun_mul (hX q p)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hT).congr_deriv ?_
  simp only [Complex.reCLM_apply, Matrix.trace, Matrix.diag, Matrix.add_apply,
    Matrix.mul_apply, Finset.sum_add_distrib]

/-- The entries of `(C + tD)(C + tD)ᴴ` have derivative `D Cᴴ + C Dᴴ` at `t = 0`. -/
theorem closedShellDensity_hasDerivAt_entry (C D : Matrix ao occ ℂ) (i j : ao) :
    HasDerivAt (fun t : ℝ => ((C + t • D) * (C + t • D)ᴴ) i j)
      ((D * Cᴴ + C * Dᴴ) i j) 0 := by
  have hk : ∀ k, HasDerivAt
      (fun t : ℝ => (C i k + t • D i k) * (star (C j k) + t • star (D j k)))
      (D i k * star (C j k) + C i k * star (D j k)) 0 := by
    intro k
    have h1 : HasDerivAt (fun t : ℝ => C i k + t • D i k) (D i k) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (D i k)).const_add (C i k)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => star (C j k) + t • star (D j k)) (star (D j k)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (star (D j k))).const_add (star (C j k))
      simpa using this
    have := h1.fun_mul h2
    simpa using this
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) => hk k
  have hfun : (fun t : ℝ => ((C + t • D) * (C + t • D)ᴴ) i j) =
      fun t : ℝ => ∑ k, (C i k + t • D i k) * (star (C j k) + t • star (D j k)) := by
    funext t
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.smul_apply, star_add, star_smul, star_trivial]
  rw [hfun]
  refine hs.congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_add_distrib]

/-- **MF-03.3.** The first variation of the closed-shell energy along `C + tD` is
`4 Re Tr(Dᴴ F(C Cᴴ) C)`. -/
theorem closedShellEnergy_hasDerivAt (h : Matrix ao ao ℂ) (eri : ao → ao → ao → ao → ℂ)
    (hOneBody : h.IsHermitian) (hPair : ∀ p q r s, eri p q r s = eri r s p q)
    (hConj : ∀ p q r s, star (eri p q r s) = eri q p s r) (C D : Matrix ao occ ℂ) :
    HasDerivAt (fun t : ℝ => closedShellEnergy h eri ((C + t • D) * (C + t • D)ᴴ))
      (4 * ((Dᴴ * closedShellFock h eri (C * Cᴴ) * C).trace).re) 0 := by
  have hE := closedShellEnergy_hasDerivAt_of_entries h eri
    (X := fun t : ℝ => (C + t • D) * (C + t • D)ᴴ) (Y := D * Cᴴ + C * Dᴴ) (t₀ := 0)
    (fun i j => closedShellDensity_hasDerivAt_entry C D i j)
  refine hE.congr_deriv ?_
  simp only [zero_smul, add_zero]
  have hP : (C * Cᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self C
  have hF := closedShellFock_isHermitian h eri hOneBody hPair hConj hP
  have hsym := closedShellTwoElectron_trace_comm eri hPair (D * Cᴴ + C * Dᴴ) (C * Cᴴ)
  have hDCF : ((closedShellFock h eri (C * Cᴴ)) * (D * Cᴴ)).trace =
      star ((Dᴴ * closedShellFock h eri (C * Cᴴ) * C).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hF.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hCDF : ((closedShellFock h eri (C * Cᴴ)) * (C * Dᴴ)).trace =
      (Dᴴ * closedShellFock h eri (C * Cᴴ) * C).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have htot : (closedShellTwoElectron eri (D * Cᴴ + C * Dᴴ) * (C * Cᴴ) +
      (h + closedShellFock h eri (C * Cᴴ)) * (D * Cᴴ + C * Dᴴ)).trace =
      2 * ((closedShellFock h eri (C * Cᴴ)) * (D * Cᴴ) +
        (closedShellFock h eri (C * Cᴴ)) * (C * Dᴴ)).trace := by
    rw [Matrix.trace_add, hsym, ← Matrix.mul_add]
    simp only [closedShellFock, Matrix.add_mul, Matrix.trace_add]
    ring
  rw [htot, Matrix.trace_add, hDCF, hCDF]
  have h2re : (2 : ℂ).re = 2 := by norm_num
  have h2im : (2 : ℂ).im = 0 := by norm_num
  rw [Complex.mul_re, h2re, h2im, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

/-- **MF-03.4.** Closed-shell Roothaan–Hall equations with Hermitian multipliers, for the
energy and Fock matrix computed from the AO integrals. -/
theorem roothaanHall_closedShell_multipliers (S h : Matrix ao ao ℂ)
    (eri : ao → ao → ao → ao → ℂ) (C : Matrix ao occ ℂ) (hOverlap : S.PosDef)
    (hOneBody : h.IsHermitian) (hPair : ∀ p q r s, eri p q r s = eri r s p q)
    (hConj : ∀ p q r s, star (eri p q r s) = eri q p s r) (hNormalize : Cᴴ * S * C = 1) :
    (closedShellFock h eri (C * Cᴴ)).IsHermitian ∧
      (Cᴴ * closedShellFock h eri (C * Cᴴ) * C).IsHermitian ∧
      (roothaanHallStationary (fun C' => closedShellEnergy h eri (C' * C'ᴴ)) S C ↔
        closedShellFock h eri (C * Cᴴ) * C =
          S * C * (Cᴴ * closedShellFock h eri (C * Cᴴ) * C)) := by
  have hF := closedShellFock_isHermitian h eri hOneBody hPair hConj
    (Matrix.isHermitian_mul_conjTranspose_self C)
  exact ⟨hF, roothaanHall_multipliers (fun C' => closedShellEnergy h eri (C' * C'ᴴ)) S
    (closedShellFock h eri (C * Cᴴ)) C hOverlap hF hNormalize
    (closedShellEnergy_hasDerivAt h eri hOneBody hPair hConj C)⟩

/-- **MF-03.5.** Self-consistent closed-shell Roothaan–Hall equations: constrained
stationarity of the energy computed from the AO integrals holds iff an occupied unitary
rotation gives orbitals with `F(C'C'ᴴ) C' = S C' ε`. -/
theorem roothaanHall_closedShell_canonical (S h : Matrix ao ao ℂ)
    (eri : ao → ao → ao → ao → ℂ) (C : Matrix ao occ ℂ) (hOverlap : S.PosDef)
    (hOneBody : h.IsHermitian) (hPair : ∀ p q r s, eri p q r s = eri r s p q)
    (hConj : ∀ p q r s, star (eri p q r s) = eri q p s r) (hNormalize : Cᴴ * S * C = 1) :
    roothaanHallStationary (fun C' => closedShellEnergy h eri (C' * C'ᴴ)) S C ↔
      ∃ (U : Matrix.unitaryGroup occ ℂ) (ε : occ → ℝ),
        let C' := C * (U : Matrix occ occ ℂ)
        C'ᴴ * S * C' = 1 ∧ C' * C'ᴴ = C * Cᴴ ∧
          closedShellFock h eri (C' * C'ᴴ) * C' =
            S * C' * Matrix.diagonal (fun i => (ε i : ℂ)) := by
  have hF := closedShellFock_isHermitian h eri hOneBody hPair hConj
    (Matrix.isHermitian_mul_conjTranspose_self C)
  rw [roothaanHall_canonical (fun C' => closedShellEnergy h eri (C' * C'ᴴ)) S
    (closedShellFock h eri (C * Cᴴ)) C hOverlap hF hNormalize
    (closedShellEnergy_hasDerivAt h eri hOneBody hPair hConj C)]
  constructor
  · rintro ⟨U, ε, hU⟩
    obtain ⟨h1, h2, h3⟩ := hU
    refine ⟨U, ε, h1, h2, ?_⟩
    rw [h2]
    exact h3
  · rintro ⟨U, ε, hU⟩
    obtain ⟨h1, h2, h3⟩ := hU
    refine ⟨U, ε, h1, h2, ?_⟩
    rw [h2] at h3
    exact h3

end Coelestis.MeanField
