import Coelestis.Plasma.WoltjerGaugeInduction

set_option autoImplicit false

open Coelestis.Plasma

open scoped InnerProductSpace

example (t : ℝ) : ⟪(1 : ℝ), (2 : ℝ)⟫_ℝ = ⟪(1 : ℝ), (2 : ℝ)⟫_ℝ := by
  exact woltjer_gauge_induction_helicity (fun x : ℝ => 2 * x)
    (fun _ => 1) (fun _ => 2) (fun _ => 0) (fun _ => 0)
    (fun _ => by simpa using hasDerivAt_const _ (1 : ℝ))
    (fun _ => by simpa using hasDerivAt_const _ (2 : ℝ))
    (fun _ => by norm_num)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) t

/-- PL-52: a non-static field. On `H = ℂ` with the real inner product and `curl = id`, the
potential and field `A = B = e^{it}` rotate with induction source `S = i e^{it} ⊥ B`
(non-zero), and the helicity `⟪A, B⟫ = 1` is conserved. The gauge term is `G = 0`. -/
example (t : ℝ) :
    ⟪Complex.exp (t * Complex.I), Complex.exp (t * Complex.I)⟫_ℝ =
      ⟪Complex.exp ((0 : ℝ) * Complex.I), Complex.exp ((0 : ℝ) * Complex.I)⟫_ℝ := by
  have hD : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := fun t => by
    have h := ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp
    convert h using 1
    simp
  exact woltjer_gauge_induction_helicity id (fun s : ℝ => Complex.exp (s * Complex.I))
    (fun s : ℝ => Complex.exp (s * Complex.I))
    (fun s : ℝ => Complex.exp (s * Complex.I) * Complex.I) (fun _ => 0)
    (fun s => by simpa using hD s) (fun s => hD s) (fun _ => rfl) (fun _ => rfl)
    (fun s => by
      simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.I_re, Complex.I_im]
      ring)
    (fun _ => inner_zero_left _) t
