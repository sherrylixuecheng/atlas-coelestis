import Coelestis.Plasma.WoltjerPeriodicHelicity

/-!
# PL-06 · Propagation of the magnetic divergence constraint

For a jointly twice continuously differentiable magnetic field obeying
a curl-form induction equation, the spatial divergence has zero time
derivative. The proof commutes the mixed partial derivatives of the
magnetic field and uses the existing divergence-of-curl identity on
each spatial slice of the induction flux. The physical ideal-MHD
flux is the velocity crossed with the magnetic field. No initial
divergence constraint is needed for conservation; initially zero
divergence is then preserved. These are classical pointwise results.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open scoped BigOperators

/-- The divergence of a classical magnetic field is constant in time under
curl-form induction, in particular for the ideal induction flux. -/
theorem ideal_mhd_divergence_preserved
    (B : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hB : ContDiff ℝ 2 B) (hF : ∀ t, ContDiff ℝ 2 (F t))
    (hInd : ∀ t x, fderiv ℝ B (t, x) (1, 0) = torusCurl (F t) x)
    (s t : ℝ) (x : Fin 3 → ℝ) :
    torusDiv (fun y ↦ B (t, y)) x = torusDiv (fun y ↦ B (s, y)) x := by
  let E := Fin 3 → ℝ
  let e (i : Fin 3) : E := Pi.single i 1
  let P (i : Fin 3) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hSlice (r : ℝ) (i : Fin 3) :
      torusPartial i (fun y ↦ B (r, y) i) x = fderiv ℝ B (r, x) (0, e i) i := by
    have hJoint := (P i).hasFDerivAt.comp (r, x)
      ((hB.differentiable (by norm_num)) (r, x)).hasFDerivAt
    have hSp := hJoint.comp x (hasFDerivAt_prodMk_right r x)
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (e i)) hSp.fderiv
  have hDiagonal (r : ℝ) (i : Fin 3) :
      HasDerivAt (fun u : ℝ ↦ torusPartial i (fun y ↦ B (u, y) i) x)
        (torusPartial i (fun y ↦ torusCurl (F r) y i) x) r := by
    let D := fderiv ℝ (fderiv ℝ B) (r, x)
    have hD : HasFDerivAt (fderiv ℝ B) D (r, x) :=
      ((hB.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hSym := (hB.contDiffAt (x := (r, x))).isSymmSndFDerivAt (by simp)
    have hSp := ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).hasFDerivAt.comp
      (r, x) hD).comp x (hasFDerivAt_prodMk_right r x)
    change HasFDerivAt (fun y : E ↦ fderiv ℝ B (r, y) (1, 0)) _ x at hSp
    rw [show (fun y : E ↦ fderiv ℝ B (r, y) (1, 0)) = torusCurl (F r) from
      funext (hInd r)] at hSp
    have hSpCoord := (P i).hasFDerivAt.comp x hSp
    have hMixed :
        D (1, 0) (0, e i) i = torusPartial i (fun y ↦ torusCurl (F r) y i) x := by
      calc
        _ = D (0, e i) (1, 0) i :=
          congrArg (fun v : E ↦ v i) (hSym (1, 0) (0, e i))
        _ = _ := (congrArg (fun L : E →L[ℝ] ℝ ↦ L (e i)) hSpCoord.fderiv).symm
    have hTime := (((ContinuousLinearMap.apply ℝ E ((0 : ℝ), e i)).hasFDerivAt.comp
      (r, x) hD).comp r (hasFDerivAt_prodMk_left r x)).hasDerivAt
    change HasDerivAt (fun u : ℝ ↦ fderiv ℝ B (u, x) (0, e i))
      (D (1, 0) (0, e i)) r at hTime
    rw [show (fun u : ℝ ↦ torusPartial i (fun y ↦ B (u, y) i) x) =
      (fun u : ℝ ↦ fderiv ℝ B (u, x) (0, e i) i) from funext (fun u => hSlice u i),
      ← hMixed]
    exact hasDerivAt_pi.mp hTime i
  have hZero (r : ℝ) :
      HasDerivAt (fun u : ℝ ↦ torusDiv (fun y ↦ B (u, y)) x) 0 r := by
    have h := HasDerivAt.sum (u := Finset.univ) (fun i _ ↦ hDiagonal r i)
    change HasDerivAt (fun u : ℝ ↦ torusDiv (fun y ↦ B (u, y)) x)
      (torusDiv (torusCurl (F r)) x) r at h
    simpa only [torusDiv_torusCurl (F r) (hF r) x] using h
  exact is_const_of_deriv_eq_zero (fun r ↦ (hZero r).differentiableAt)
    (fun r ↦ (hZero r).deriv) t s

end Coelestis.Plasma
