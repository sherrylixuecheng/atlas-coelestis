import Coelestis.Microstructure.MullinsSekerkaMixedDegreeFlow

/-!
# MK-12 · Angular Hessian trace of a harmonic homogeneous height

The chart trace needed for the one-sided Mullins–Sekerka curvature
term (1963), `mullins1963morphological`, doi:10.1063/1.1702607,
is the sum of the second derivatives along two orthonormal sphere
directions. After pulling the polynomial back by the orthogonal frame,
each chart line has the acceleration of the sphere. Its contribution
is minus the radial derivative. Harmonicity replaces the two ambient
tangential derivatives by minus the second radial derivative and
homogeneity evaluates both radial derivatives. The result gives the
exact spherical eigenvalue at every frame centre.

The harmonic polynomial submodule and orthogonal action are from
Apache-2.0 `gleason-theorem-lean` at commit
`6d574e041bcde06c43b7010caa56bbb87f8cb342`. This is a local sphere
chart identity for a harmonic homogeneous polynomial of one degree.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter SphericalHarmonics
open scoped Topology BigOperators

namespace Coelestis.Microstructure

open private chartHeightJet from Coelestis.Microstructure.MullinsSekerkaSectoralResidual

private theorem polynomialAlong_hasDerivAt (p : Poly3) (v : ℝ → Fin 3 → ℝ)
    (d : Fin 3 → ℝ) (t : ℝ) (hv : ∀ i, HasDerivAt (fun u => v u i) (d i) t) :
    HasDerivAt (fun u => MvPolynomial.eval (v u) p)
      (∑ i : Fin 3, MvPolynomial.eval (v t) (MvPolynomial.pderiv i p) * d i) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p j hp =>
    apply (show HasDerivAt (fun u => MvPolynomial.eval (v u) (p * MvPolynomial.X j)) _ t by
      simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul (hv j)).congr_deriv
    fin_cases j <;>
      simp [Fin.sum_univ_three, MvPolynomial.pderiv_X] <;> ring

private theorem polynomialAlong_second (p : Poly3) (v : ℝ → Fin 3 → ℝ)
    (hv : ∀ i, ContDiffAt ℝ 2 (fun t => v t i) 0) :
    iteratedDeriv 2 (fun t => MvPolynomial.eval (v t) p) 0 =
      ∑ i : Fin 3,
        ((∑ j : Fin 3, MvPolynomial.eval (v 0) (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) *
          deriv (fun t => v t j) 0) * deriv (fun t => v t i) 0 +
        MvPolynomial.eval (v 0) (MvPolynomial.pderiv i p) * iteratedDeriv 2 (fun t => v t i) 0) := by
  have hSecond (f : ℝ → ℝ) :
      iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hNearby : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ContDiffAt ℝ 2 (fun u => v u i) t :=
    Filter.eventually_all.mpr (fun i => (hv i).eventually (by simp))
  have hDerivEq : deriv (fun t => MvPolynomial.eval (v t) p) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ i : Fin 3, MvPolynomial.eval (v t) (MvPolynomial.pderiv i p) * deriv (fun u => v u i) t := by
    filter_upwards [hNearby] with t ht
    exact (polynomialAlong_hasDerivAt p v _ t
      (fun i => ((ht i).differentiableAt (by decide)).hasDerivAt)).deriv
  have hTerm (i : Fin 3) := (polynomialAlong_hasDerivAt (MvPolynomial.pderiv i p) v _ 0
      (fun j => ((hv j).differentiableAt (by decide)).hasDerivAt)).fun_mul
      (((hv i).derivWithin (m := 1) (by decide)).differentiableAt (by decide)).hasDerivAt
  have h := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun i _ => hTerm i)
    |>.congr_of_eventuallyEq hDerivEq
  simp only [hSecond]
  exact h.deriv

private theorem polynomialAlong_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Poly3) (v : E → Fin 3 → ℝ) (x : E)
    (hv : ∀ i, ContDiffAt ℝ 2 (fun t => v t i) x) :
    ContDiffAt ℝ 2 (fun t => MvPolynomial.eval (v t) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : E => a) x)
  | add p q hp hq =>
    convert hp.add hq using 1
    funext t
    simp [map_add]
  | mul_X p i hp =>
    convert hp.mul (hv i) using 1
    funext t
    simp [map_mul]

set_option maxHeartbeats 1000000 in

/-- The Hessian trace in any orthonormal radial chart is the spherical
harmonic eigenvalue times the polynomial's value at the chart centre. -/
theorem mullinsSekerka_harmonic_frame_chart_trace (m : ℕ) (Q : Rotation) (P : Poly3)
    (hP : P ∈ harmonicHomogeneousSubmodule (m + 1)) :
    let H := mullinsSekerkaMixedFrameHeight Q P
    ContDiffAt ℝ 2 (Function.uncurry H) (0, 0) ∧
    iteratedDeriv 2 (fun x => H x 0) 0 + iteratedDeriv 2 (H 0) 0 =
      -(((m : ℝ) + 1) * ((m : ℝ) + 2)) * H 0 0 := by
  let p := Rotation.compPolynomial Q.symm P
  let evalAt := fun (v : Fin 3 → ℝ) (q : Poly3) => MvPolynomial.eval v q
  let north : Fin 3 → ℝ := ![0, 0, 1]
  let z := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let H := mullinsSekerkaMixedFrameHeight Q P
  have hp : p ∈ harmonicHomogeneousSubmodule (m + 1) :=
    Rotation.compPolynomial_mem_harmonicHomogeneousSubmodule Q.symm (m + 1) hP
  have hHom : p.IsHomogeneous (m + 1) := hp.1
  have hLap : ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) = 0 := hp.2
  have hChart (x y : ℝ) : H x y = evalAt ![x, y, Real.sqrt (1 - x ^ 2 - y ^ 2)] p := by
    unfold H mullinsSekerkaMixedFrameHeight evalAt p
    symm
    simpa only [LinearIsometryEquiv.symm_symm] using
      Rotation.eval_compPolynomial Q.symm P
        (WithLp.toLp 2 (![x, y, Real.sqrt (1 - x ^ 2 - y ^ 2)] : Fin 3 → ℝ))
  have hCenter : H 0 0 = evalAt north p := by simpa [north] using hChart 0 0
  have hRect (i : Fin 3) :
      ContDiffAt ℝ 2 (fun v : ℝ × ℝ => (![v.1, v.2, Real.sqrt (1 - v.1 ^ 2 - v.2 ^ 2)] : Fin 3 → ℝ) i)
        (0, 0) := by
    fin_cases i
    · exact contDiffAt_fst
    · exact contDiffAt_snd
    · change ContDiffAt ℝ 2 (fun v : ℝ × ℝ => Real.sqrt (1 - v.1 ^ 2 - v.2 ^ 2)) (0, 0)
      exact (show ContDiffAt ℝ 2 (fun v : ℝ × ℝ => 1 - v.1 ^ 2 - v.2 ^ 2) (0, 0) by fun_prop).sqrt
        (by norm_num)
  refine ⟨?_, ?_⟩
  · change ContDiffAt ℝ 2 (fun v : ℝ × ℝ => H v.1 v.2) (0, 0)
    simp_rw [hChart]
    exact polynomialAlong_smooth p _ (0, 0) hRect
  obtain ⟨hz, hdz, hddz⟩ := chartHeightJet
  change ContDiffAt ℝ 2 z 0 at hz
  change deriv z 0 = 0 at hdz
  change iteratedDeriv 2 z 0 = -1 at hddz
  have hz0 : z 0 = 1 := by simp [z]
  have hId : ContDiffAt ℝ 2 (fun t : ℝ => t) 0 := contDiffAt_id
  have hX : iteratedDeriv 2 (fun t => H t 0) 0 =
      evalAt north (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p)) -
        evalAt north (MvPolynomial.pderiv 2 p) := by
    have hLine : (fun t => H t 0) = fun t => evalAt ![t, 0, z t] p := by
      funext t
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, z] using hChart t 0
    have hv (i : Fin 3) : ContDiffAt ℝ 2 (fun t => (![t, 0, z t] : Fin 3 → ℝ) i) 0 := by
      fin_cases i
      · exact hId
      · exact contDiffAt_const
      · exact hz
    rw [hLine]
    simpa [Fin.sum_univ_three, evalAt, north, hz0, hdz, hddz, iteratedDeriv_const,
      iteratedDeriv_fun_id, sub_eq_add_neg] using polynomialAlong_second p (fun t => ![t, 0, z t]) hv
  have hY : iteratedDeriv 2 (H 0) 0 =
      evalAt north (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 p)) -
        evalAt north (MvPolynomial.pderiv 2 p) := by
    have hLine : H 0 = fun t => evalAt ![0, t, z t] p := by
      funext t
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, z] using hChart 0 t
    have hv (i : Fin 3) : ContDiffAt ℝ 2 (fun t => (![0, t, z t] : Fin 3 → ℝ) i) 0 := by
      fin_cases i
      · exact contDiffAt_const
      · exact hId
      · exact hz
    rw [hLine]
    simpa [Fin.sum_univ_three, evalAt, north, hz0, hdz, hddz, iteratedDeriv_const,
      iteratedDeriv_fun_id, sub_eq_add_neg] using polynomialAlong_second p (fun t => ![0, t, z t]) hv
  have hRadial (t : ℝ) : evalAt ![0, 0, t] p = t ^ (m + 1) * evalAt north p := by
    have hx : (t • north) = ![0, 0, t] := by
      ext i
      fin_cases i <;> simp [north]
    simpa only [hx, smul_eq_mul, evalAt] using hHom.eval_smul t north
  have hRadialDeriv (t : ℝ) :
      HasDerivAt (fun u => evalAt ![0, 0, u] p) (evalAt ![0, 0, t] (MvPolynomial.pderiv 2 p)) t := by
    have hv (i : Fin 3) : HasDerivAt (fun u => (![0, 0, u] : Fin 3 → ℝ) i) (north i) t := by
      fin_cases i
      · exact hasDerivAt_const t 0
      · exact hasDerivAt_const t 0
      · exact hasDerivAt_id' t
    simpa [Fin.sum_univ_three, north, evalAt] using
      polynomialAlong_hasDerivAt p (fun u => ![0, 0, u]) north t hv
  have hFirst (t : ℝ) : evalAt ![0, 0, t] (MvPolynomial.pderiv 2 p) =
      ((m : ℝ) + 1) * t ^ m * evalAt north p := by
    have hd := ((hasDerivAt_pow (m + 1) t).mul_const (evalAt north p)).deriv
    rw [← (hRadialDeriv t).deriv, show (fun u => evalAt ![0, 0, u] p) =
      (fun u => u ^ (m + 1) * evalAt north p) from funext hRadial]
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel_right] using hd
  have hFirstAt : evalAt north (MvPolynomial.pderiv 2 p) = ((m : ℝ) + 1) * evalAt north p := by
    simpa [north] using hFirst 1
  have hSecondAt : evalAt north (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 p)) =
      (m : ℝ) * ((m : ℝ) + 1) * evalAt north p := by
    have hv (i : Fin 3) : HasDerivAt (fun u => (![0, 0, u] : Fin 3 → ℝ) i) (north i) 1 := by
      fin_cases i
      · exact hasDerivAt_const 1 0
      · exact hasDerivAt_const 1 0
      · exact hasDerivAt_id' 1
    have hd : deriv (fun t => evalAt ![0, 0, t] (MvPolynomial.pderiv 2 p)) 1 =
        evalAt north (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 p)) := by
      simpa [Fin.sum_univ_three, north, evalAt] using
        (polynomialAlong_hasDerivAt (MvPolynomial.pderiv 2 p) (fun u => ![0, 0, u]) north 1 hv).deriv
    rw [← hd, show (fun t => evalAt ![0, 0, t] (MvPolynomial.pderiv 2 p)) =
      (fun t => ((m : ℝ) + 1) * t ^ m * evalAt north p) from funext hFirst]
    have h := (((hasDerivAt_pow m (1 : ℝ)).const_mul ((m : ℝ) + 1)).mul_const (evalAt north p)).deriv
    simpa only [one_pow, mul_one, mul_comm ((m : ℝ) + 1)] using h
  have hZero : evalAt north (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p)) +
      evalAt north (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 p)) +
      evalAt north (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 p)) = 0 := by
    simpa only [evalAt, map_sum, map_add, map_zero, Fin.sum_univ_three, add_assoc] using
      congrArg (MvPolynomial.eval north) hLap
  change iteratedDeriv 2 (fun x => H x 0) 0 + iteratedDeriv 2 (H 0) 0 = _ * H 0 0
  rw [hX, hY, hCenter]
  linear_combination hZero - hSecondAt - 2 * hFirstAt

end Coelestis.Microstructure
