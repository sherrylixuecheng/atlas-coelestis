import Coelestis.MeanField.RoothaanHall
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# RS-08 / MF-03 · Pulay correction for closed-shell Roothaan–Hall energy

In a finite possibly complex AO basis with variable overlap, the electronic
closed-shell energy derivative contains explicit one- and two-electron
integral terms and the energy-weighted overlap correction. The occupied
coefficient curve is given and overlap-normalized locally. Its self-consistent
Fock equation is used at the reference parameter.

The proof differentiates the AO energy and the overlap normalization,
then uses the Roothaan–Hall equation to cancel the coefficient derivative.
The integral and overlap derivatives are inputs. The result concerns
electronic energy alone.
-/

set_option autoImplicit false

open Filter Matrix Coelestis.MeanField
open scoped Matrix Topology

namespace Coelestis.Response

variable {ao occ : Type*} [Fintype ao] [Fintype occ] [DecidableEq occ]

private lemma ao_mul_hasDerivAt {a b c : Type*} [Fintype b] {t₀ : ℝ}
    {A : ℝ → Matrix a b ℂ} {B : ℝ → Matrix b c ℂ} {dA : Matrix a b ℂ} {dB : Matrix b c ℂ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (dA i j) t₀)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (dB i j) t₀) (i : a) (j : c) :
    HasDerivAt (fun t => (A t * B t) i j) ((dA * B t₀ + A t₀ * dB) i j) t₀ := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      (hA i k).fun_mul (hB k j))

private lemma ao_trace_hasDerivAt {n : Type*} [Fintype n] {t₀ : ℝ}
    {A : ℝ → Matrix n n ℂ} {dA : Matrix n n ℂ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (dA i j) t₀) :
    HasDerivAt (fun t => (A t).trace) dA.trace t₀ := by
  simpa only [Matrix.trace, Matrix.diag_apply] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) => hA k k)

private lemma ao_twoElectron_hasDerivAt
    (g : ℝ → ao → ao → ao → ao → ℂ) (dg : ao → ao → ao → ao → ℂ)
    (P : ℝ → Matrix ao ao ℂ) (dP : Matrix ao ao ℂ) (t₀ : ℝ)
    (hg : ∀ p q r s, HasDerivAt (fun t => g t p q r s) (dg p q r s) t₀)
    (hP : ∀ p q, HasDerivAt (fun t => P t p q) (dP p q) t₀) (p q : ao) :
    HasDerivAt (fun t => closedShellTwoElectron (g t) (P t) p q)
      ((closedShellTwoElectron (g t₀) dP + closedShellTwoElectron dg (P t₀)) p q) t₀ := by
  simpa only [closedShellTwoElectron, Matrix.of_apply, Matrix.add_apply, Pi.sub_apply, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun r (_ : r ∈ Finset.univ) =>
      HasDerivAt.fun_sum (u := Finset.univ) fun s (_ : s ∈ Finset.univ) =>
        (hP r s).fun_mul (((hg p q s r).const_mul 2).sub (hg p r s q)))

omit [DecidableEq occ] in
private lemma ao_pulay_trace (C dC : Matrix ao occ ℂ)
    (S F dS : Matrix ao ao ℂ) (Λ : Matrix occ occ ℂ)
    (hS : S.IsHermitian) (hF : F.IsHermitian) (hΛ : Λ.IsHermitian)
    (hFC : F * C = S * C * Λ)
    (hNormalization : dCᴴ * S * C + Cᴴ * dS * C + Cᴴ * S * dC = 0) :
    (F * (dC * Cᴴ + C * dCᴴ)).trace = -((C * Λ * Cᴴ * dS).trace) := by
  have hCF : Cᴴ * F = Λ * Cᴴ * S := by
    have h := congrArg Matrix.conjTranspose hFC
    simpa only [Matrix.conjTranspose_mul, hF.eq, hS.eq, hΛ.eq, Matrix.mul_assoc] using h
  have hFirst : (F * (dC * Cᴴ)).trace = (Λ * (Cᴴ * S * dC)).trace := by
    rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, hCF]
    simp only [Matrix.mul_assoc]
  have hSecond : (F * (C * dCᴴ)).trace = (Λ * (dCᴴ * S * C)).trace := by
    rw [Matrix.trace_mul_cycle', hFC, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hShift : Cᴴ * S * dC + dCᴴ * S * C = -(Cᴴ * dS * C) := by
    have h : (Cᴴ * S * dC + dCᴴ * S * C) + Cᴴ * dS * C = 0 := by
      rw [show (Cᴴ * S * dC + dCᴴ * S * C) + Cᴴ * dS * C =
        dCᴴ * S * C + Cᴴ * dS * C + Cᴴ * S * dC by abel, hNormalization]
    exact eq_neg_of_add_eq_zero_left h
  rw [Matrix.mul_add, Matrix.trace_add, hFirst, hSecond, ← Matrix.trace_add, ← Matrix.mul_add,
    hShift, Matrix.mul_neg, Matrix.trace_neg]
  congr 1
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Electronic energy derivative on an overlap-normalized closed-shell
orbital curve that solves the self-consistent equations at the reference. -/
theorem closedShellEnergy_hasDerivAt_pulay
    (S h : ℝ → Matrix ao ao ℂ) (g : ℝ → ao → ao → ao → ao → ℂ)
    (C : ℝ → Matrix ao occ ℂ) (Λ : Matrix occ occ ℂ) (t₀ : ℝ)
    (dS dh : Matrix ao ao ℂ) (dg : ao → ao → ao → ao → ℂ)
    (dC : Matrix ao occ ℂ)
    (hS : ∀ p q, HasDerivAt (fun t => S t p q) (dS p q) t₀)
    (hh : ∀ p q, HasDerivAt (fun t => h t p q) (dh p q) t₀)
    (hg : ∀ p q r s, HasDerivAt (fun t => g t p q r s) (dg p q r s) t₀)
    (hC : ∀ p i, HasDerivAt (fun t => C t p i) (dC p i) t₀)
    (hMetric : (S t₀).IsHermitian) (hOneBody : (h t₀).IsHermitian)
    (hPair : ∀ p q r s, g t₀ p q r s = g t₀ r s p q)
    (hConj : ∀ p q r s, star (g t₀ p q r s) = g t₀ q p s r)
    (hΛ : Λ.IsHermitian)
    (hNormalized : ∀ᶠ t in 𝓝 t₀, (C t)ᴴ * S t * C t = 1)
    (hStationary :
      closedShellFock (h t₀) (g t₀) (C t₀ * (C t₀)ᴴ) * C t₀ = S t₀ * C t₀ * Λ) :
    let P₀ := C t₀ * (C t₀)ᴴ
    let W₀ := C t₀ * Λ * (C t₀)ᴴ
    HasDerivAt (fun t => closedShellEnergy (h t) (g t) (C t * (C t)ᴴ))
      ((((2 : ℂ) • dh + closedShellTwoElectron dg P₀) * P₀).trace.re -
        2 * (W₀ * dS).trace.re) t₀ := by
  dsimp only
  let P (t : ℝ) : Matrix ao ao ℂ := C t * (C t)ᴴ
  let dP : Matrix ao ao ℂ := dC * (C t₀)ᴴ + C t₀ * dCᴴ
  let F := closedShellFock (h t₀) (g t₀) (P t₀)
  have hCH (i : occ) (p : ao) :
      HasDerivAt (fun t => (C t)ᴴ i p) (dCᴴ i p) t₀ := (hC p i).star
  have hP (p q : ao) : HasDerivAt (fun t => P t p q) (dP p q) t₀ :=
    ao_mul_hasDerivAt hC hCH p q
  have hNormDeriv : dCᴴ * S t₀ * C t₀ + (C t₀)ᴴ * dS * C t₀ + (C t₀)ᴴ * S t₀ * dC = 0 := by
    ext i j
    have hProd := ao_mul_hasDerivAt (ao_mul_hasDerivAt hCH hS) hC i j
    have hEq : (fun t => ((C t)ᴴ * S t * C t) i j) =ᶠ[𝓝 t₀]
        (fun _ => (1 : Matrix occ occ ℂ) i j) :=
      hNormalized.mono fun t ht => congrArg (fun A : Matrix occ occ ℂ => A i j) ht
    have hZero := hProd.unique ((hasDerivAt_const t₀ ((1 : Matrix occ occ ℂ) i j)).congr_of_eventuallyEq hEq)
    simpa only [Matrix.add_mul, Matrix.add_apply, Matrix.zero_apply] using hZero
  have hF : F.IsHermitian :=
    closedShellFock_isHermitian _ _ hOneBody hPair hConj (Matrix.isHermitian_mul_conjTranspose_self _)
  have hPulay := ao_pulay_trace (C t₀) dC (S t₀) F dS Λ hMetric hF hΛ hStationary hNormDeriv
  change (F * dP).trace = -(((C t₀ * Λ * (C t₀)ᴴ) * dS).trace) at hPulay
  let W (t : ℝ) : Matrix ao ao ℂ := h t + closedShellFock (h t) (g t) (P t)
  let dG := closedShellTwoElectron (g t₀) dP
  let dGI := closedShellTwoElectron dg (P t₀)
  let dW := dh + (dh + (dG + dGI))
  have hW (p q : ao) : HasDerivAt (fun t => W t p q) (dW p q) t₀ := by
    simpa only [W, dW, dG, dGI, closedShellFock, Matrix.add_apply] using
      (hh p q).fun_add ((hh p q).fun_add (ao_twoElectron_hasDerivAt g dg P dP t₀ hg hP p q))
  have hTrace := ao_trace_hasDerivAt (ao_mul_hasDerivAt hW hP)
  have hEnergy := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hTrace
  refine hEnergy.congr_deriv ?_
  have hTr : (dW * P t₀ + W t₀ * dP).trace =
      (((2 : ℂ) • dh + dGI) * P t₀).trace + 2 * (F * dP).trace := by
    have hPairTr : (dG * P t₀).trace = (closedShellTwoElectron (g t₀) (P t₀) * dP).trace :=
      closedShellTwoElectron_trace_comm (g t₀) hPair dP (P t₀)
    simp only [dW, W, Matrix.add_mul, Matrix.trace_add, smul_mul_assoc, Matrix.trace_smul,
      smul_eq_mul, hPairTr, F, closedShellFock]
    ring
  change (dW * P t₀ + W t₀ * dP).trace.re = _
  rw [hTr, hPulay]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re]
  norm_num [dGI, P, sub_eq_add_neg]

end Coelestis.Response
