import Coelestis.QuantumFieldTheory.GellMannLowAdiabaticEstimate
import Coelestis.QuantumFieldTheory.GellMannLowIncomingComparison

/-!
# QF-125 · Adiabatic estimate for a two-band Hamiltonian with variable gap

Setting: a unital C⋆-algebra `A` (for example the bounded operators on a Hilbert space).
`P t` is a twice differentiable path of self-adjoint idempotents and the Hamiltonian
`H t = a t • P t + (a t + g t) • (1 - P t)` has two bands separated by a gap `g t ≥ δ > 0`.
The physical evolution solves the Schrödinger equation `ε U' = -i H U` with `U 0 = 1`, where
`ε > 0` is the adiabatic parameter. The comparison evolution `Y` solves
`Y' = Y (i H / ε - K)` with `Y 0 = 1`, where `K = P' P - P P'` is Kato's generator.

Assumptions: the gap derivative is continuous and bounded, `P''` is continuous, and both
`P'` and `P''` decay like `D e^{-t}` on the half-line `t ≥ 0`.

Conclusions, all derived rather than assumed: `U t` and `Y t` are unitary, `Y` transports the
band projection (`Y t P t = P 0 Y t`), the leakage `‖(1 - P t) U t P 0‖` out of the initial
band is `O(ε)` uniformly in `t` with an explicit constant, and `Y t U t` has a limit `L` as
`t → ∞` with `‖L - 1‖ = O(ε)`.

Proof sketch: `P² = P` and `P* = P` give `P' P + P P' = P'` and a skew-adjoint `K` with
`[K, P] = P'`. Unitarity follows because `U* U` and `Y Y*` have zero derivative and the
complementary paths `1 - U U*`, `1 - Y* Y` are continuous paths of projections starting at
`0`, whose norms take only the values `0` and `1`. Transport follows because `Y P Y*` has zero
derivative. With `X = g⁻¹ P'`, `[H, X] = K`, so integrating `Y X U` by parts gives the
finite-time bound and, on the half-line, the incoming comparison limit.

Not covered: general (more than two band) spectra with a gap, and the existence of `U` and
`Y`, which are supplied as solutions. Catalogue id: QF-125 (QF-125.2); related parent QF-31.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- A path whose derivative vanishes on the half-line is constant there. -/
theorem gellMannLow_const_of_hasDerivAt_zero_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E)
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f 0 t) : ∀ t ∈ Ici (0 : ℝ), f t = f 0 := by
  intro t ht
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (f := f)
    (f' := fun _ => 0)
    (fun x hx => hf x (by rw [uIcc_of_le (mem_Ici.mp ht)] at hx; exact hx.1))
    (continuous_const.intervalIntegrable 0 t)
  simp only [intervalIntegral.integral_zero] at h
  exact sub_eq_zero.mp h.symm

/-- A continuous path of self-adjoint idempotents that starts at `0` stays at `0`, since the
norm of such an element is `0` or `1`. -/
theorem gellMannLow_starProjection_path_eq_zero {A : Type*} [CStarAlgebra A] (Q : ℝ → A)
    (hQ : ContinuousOn Q (Ici 0)) (hProj : ∀ t ∈ Ici (0 : ℝ), IsStarProjection (Q t))
    (h0 : Q 0 = 0) : ∀ t ∈ Ici (0 : ℝ), Q t = 0 := by
  have hval (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : ‖Q t‖ = 0 ∨ ‖Q t‖ = 1 := by
    have h : ‖Q t‖ * ‖Q t‖ = ‖Q t‖ := by
      rw [← CStarRing.norm_star_mul_self, (hProj t ht).isSelfAdjoint.star_eq,
        (hProj t ht).isIdempotentElem.eq]
    have h' : ‖Q t‖ * (‖Q t‖ - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (sub_eq_zero.mp h1)
  intro t ht
  by_contra hne
  have h1 : ‖Q t‖ = 1 := (hval t ht).resolve_left (by rwa [norm_eq_zero])
  have hc : ContinuousOn (fun s => ‖Q s‖) (Icc 0 t) :=
    (hQ.mono fun s (hs : s ∈ Icc (0 : ℝ) t) => mem_Ici.mpr hs.1).norm
  obtain ⟨s, hs, hs''⟩ : ∃ s ∈ Icc 0 t, ‖Q s‖ = 1 / 2 := intermediate_value_Icc (mem_Ici.mp ht) hc
    (show (1 / 2 : ℝ) ∈ Icc ‖Q 0‖ ‖Q t‖ by rw [h0, norm_zero, h1]; norm_num)
  rcases hval s (mem_Ici.mpr hs.1) with h | h <;> rw [h] at hs'' <;> norm_num at hs''

/-- An isometry `x* x = 1` in a C⋆-algebra has norm at most `1`. -/
theorem gellMannLow_norm_le_one_of_star_mul_self {A : Type*} [CStarAlgebra A] (x : A)
    (hx : star x * x = 1) : ‖x‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim x 0, norm_zero]; exact zero_le_one
  · have h : ‖x‖ * ‖x‖ = 1 := by rw [← CStarRing.norm_star_mul_self, hx, norm_one]
    nlinarith [norm_nonneg x]

/-- Adiabatic estimate for a two-band Hamiltonian with a variable gap on the half-line: the
evolutions are unitary, the comparison evolution transports the band projection, the leakage
out of the initial band is `O(ε)` uniformly in time, and `Y U` has a limit within `O(ε)` of `1`. -/
theorem gellMannLow_variableGap_adiabatic {A : Type*} [CStarAlgebra A]
    (U Y P dP ddP : ℝ → A) (a g dg : ℝ → ℝ) (δ ε D M : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hProj : ∀ t, IsStarProjection (P t))
    (hGap : ∀ t, δ ≤ g t) (hGapDeriv : ∀ t, HasDerivAt g (dg t) t)
    (hGapDerivCont : Continuous dg) (hGapDerivBound : ∀ t, |dg t| ≤ M)
    (hdP : ∀ t, HasDerivAt P (dP t) t) (hddP : ∀ t, HasDerivAt dP (ddP t) t)
    (hddPCont : Continuous ddP)
    (hdPDecay : ∀ t ∈ Ici (0 : ℝ), ‖dP t‖ ≤ D * Real.exp (-t))
    (hddPDecay : ∀ t ∈ Ici (0 : ℝ), ‖ddP t‖ ≤ D * Real.exp (-t))
    (hU₀ : U 0 = 1) (hY₀ : Y 0 = 1) :
    let H : ℝ → A := fun t => a t • P t + (a t + g t) • (1 - P t)
    let K : ℝ → A := fun t => dP t * P t - P t * dP t
    let X : ℝ → A := fun t => (g t)⁻¹ • dP t
    let R : ℝ → A := fun t =>
      (-(dg t) / g t ^ 2) • dP t + (g t)⁻¹ • ddP t - K t * X t
    (∀ t ∈ Ici (0 : ℝ), HasDerivAt U (-((Complex.I / (ε : ℂ)) • (H t * U t))) t) →
    (∀ t ∈ Ici (0 : ℝ), HasDerivAt Y (Y t * ((Complex.I / (ε : ℂ)) • H t - K t)) t) →
    (∀ t ∈ Ici (0 : ℝ), U t ∈ unitary A ∧ Y t ∈ unitary A ∧ Y t * P t = P 0 * Y t ∧
        ‖(1 - P t) * U t * P 0‖ ≤ ε * (‖X 0‖ + ‖X t‖ + ∫ s in Ioi (0 : ℝ), ‖R s‖)) ∧
      ∃ L : A, Tendsto (fun t => Y t * U t) atTop (𝓝 L) ∧
        ‖L - 1‖ ≤ ε * (‖X 0‖ + ∫ s in Ioi (0 : ℝ), ‖R s‖) := by
  intro H K X R hUd hYd
  set c : ℂ := Complex.I / (ε : ℂ) with hc
  have hcstar : star c = -c := by
    rw [hc, Complex.star_def, map_div₀, Complex.conj_I, Complex.conj_ofReal, neg_div]
  -- The band projection and its derivatives.
  have hPs (t : ℝ) : star (P t) = P t := (hProj t).isSelfAdjoint.star_eq
  have hPP (t : ℝ) : P t * P t = P t := (hProj t).isIdempotentElem.eq
  have hPn (t : ℝ) : ‖P t‖ ≤ 1 := IsStarProjection.norm_le _ (hProj t)
  have hdPs (t : ℝ) : star (dP t) = dP t := by
    have h : HasDerivAt (fun s => star (P s)) (star (dP t)) t := (hdP t).star
    simp only [hPs] at h
    exact h.unique (hdP t)
  have hdPid (t : ℝ) : dP t * P t + P t * dP t = dP t := by
    have h : HasDerivAt (fun s => P s * P s) (dP t * P t + P t * dP t) t :=
      (hdP t).mul (hdP t)
    simp only [hPP] at h
    exact h.unique (hdP t)
  have hKP (t : ℝ) : K t * P t - P t * K t = dP t :=
    gellMannLow_projection_transport (P t) (dP t) (hPP t) (hdPid t)
  have hKs (t : ℝ) : star (K t) = -K t := by
    simp only [K, star_sub, star_mul, hPs, hdPs, neg_sub]
  have hHs (t : ℝ) : star (H t) = H t := by
    simp only [H, star_add, star_smul, star_sub, star_one, hPs, star_trivial]
  have hHP (t : ℝ) : H t * P t = P t * H t := by
    simp only [H, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul,
      mul_one, hPP]
  have hMs (t : ℝ) : star (c • H t - K t) = -(c • H t - K t) := by
    rw [star_sub, star_smul, hcstar, hHs, hKs, neg_smul]
    abel
  have hMP (t : ℝ) : (c • H t - K t) * P t - P t * (c • H t - K t) = -dP t := by
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hHP, ← hKP t]
    abel
  have hg (t : ℝ) : 0 < g t := hδ.trans_le (hGap t)
  have hprim (t : ℝ) : H t * X t - X t * H t = K t := by
    have he : a t + g t - a t = g t := by ring
    simpa [H, X, K, he] using gellMannLow_twoBand_primitive (P t) (dP t) (a t) (a t + g t)
      (by rw [he]; exact (hg t).ne')
  -- Continuity of the evolutions.
  have hUc : ContinuousOn U (Ici 0) := fun t ht => (hUd t ht).continuousAt.continuousWithinAt
  have hYc : ContinuousOn Y (Ici 0) := fun t ht => (hYd t ht).continuousAt.continuousWithinAt
  -- Unitarity of `U`.
  have hUiso : ∀ t ∈ Ici (0 : ℝ), star (U t) * U t = 1 := by
    have key (u h : A) (hh : star h = h) :
        star (-(c • (h * u))) * u + star u * -(c • (h * u)) = 0 := by
      rw [star_neg, star_smul, star_mul, hh, hcstar]
      simp only [neg_smul, mul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc,
        neg_neg, add_neg_cancel]
    have h := gellMannLow_const_of_hasDerivAt_zero_Ici (fun s => star (U s) * U s)
      (fun t ht => by
        have hd := ((hUd t ht).star).mul (hUd t ht)
        exact hd.congr_deriv (by simpa only [Pi.mul_apply] using key (U t) (H t) (hHs t)))
    intro t ht
    simpa [hU₀] using h t ht
  have hUco : ∀ t ∈ Ici (0 : ℝ), U t * star (U t) = 1 := by
    have h := gellMannLow_starProjection_path_eq_zero (fun s => 1 - U s * star (U s))
      (continuousOn_const.sub (hUc.mul hUc.star))
      (fun t ht => IsStarProjection.one_sub
        ⟨show U t * star (U t) * (U t * star (U t)) = U t * star (U t) by
            rw [mul_assoc, ← mul_assoc (star (U t)), hUiso t ht, one_mul],
          IsSelfAdjoint.mul_star_self (U t)⟩)
      (by simp [hU₀])
    intro t ht
    exact (sub_eq_zero.mp (h t ht)).symm
  -- Unitarity of `Y`.
  have hYco : ∀ t ∈ Ici (0 : ℝ), Y t * star (Y t) = 1 := by
    have key (y m : A) (hm : star m = -m) : y * m * star y + y * star (y * m) = 0 := by
      rw [star_mul, hm]
      noncomm_ring
    have h := gellMannLow_const_of_hasDerivAt_zero_Ici (fun s => Y s * star (Y s))
      (fun t ht => by
        have hd := (hYd t ht).mul ((hYd t ht).star)
        exact hd.congr_deriv (by simpa only [Pi.mul_apply] using key (Y t) _ (hMs t)))
    intro t ht
    simpa [hY₀] using h t ht
  have hYiso : ∀ t ∈ Ici (0 : ℝ), star (Y t) * Y t = 1 := by
    have h := gellMannLow_starProjection_path_eq_zero (fun s => 1 - star (Y s) * Y s)
      (continuousOn_const.sub (hYc.star.mul hYc))
      (fun t ht => IsStarProjection.one_sub
        ⟨show star (Y t) * Y t * (star (Y t) * Y t) = star (Y t) * Y t by
            rw [mul_assoc, ← mul_assoc (Y t), hYco t ht, one_mul],
          IsSelfAdjoint.star_mul_self (Y t)⟩)
      (by simp [hY₀])
    intro t ht
    exact (sub_eq_zero.mp (h t ht)).symm
  have hUn (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : ‖U t‖ ≤ 1 :=
    gellMannLow_norm_le_one_of_star_mul_self _ (hUiso t ht)
  have hYn (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : ‖Y t‖ ≤ 1 := by
    rw [← norm_star]
    exact gellMannLow_norm_le_one_of_star_mul_self _ (by rw [star_star]; exact hYco t ht)
  -- Transport of the band projection.
  have hTrans : ∀ t ∈ Ici (0 : ℝ), Y t * P t = P 0 * Y t := by
    have key (y m p dp : A) (hm : star m = -m) (hmp : m * p - p * m = -dp) :
        (y * m * p + y * dp) * star y + y * p * star (y * m) = 0 := by
      have hmp' : m * p = p * m - dp := by
        rw [sub_eq_iff_eq_add] at hmp
        rw [hmp]
        abel
      rw [star_mul, hm, mul_assoc y m p, hmp']
      noncomm_ring
    have h := gellMannLow_const_of_hasDerivAt_zero_Ici (fun s => Y s * P s * star (Y s))
      (fun t ht => by
        have hd := ((hYd t ht).mul (hdP t)).mul ((hYd t ht).star)
        exact hd.congr_deriv
          (by simpa only [Pi.mul_apply] using key (Y t) _ (P t) (dP t) (hMs t) (hMP t)))
    intro t ht
    have h0 : Y t * P t * star (Y t) = P 0 := by simpa [hY₀] using h t ht
    calc
      Y t * P t = Y t * P t * (star (Y t) * Y t) := by rw [hYiso t ht, mul_one]
      _ = (Y t * P t * star (Y t)) * Y t := by noncomm_ring
      _ = P 0 * Y t := by rw [h0]
  -- Bounds on the primitive and the remainder.
  have hD : 0 ≤ D := by
    have h := hdPDecay 0 (by simp)
    simp only [neg_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hM : 0 ≤ M := (abs_nonneg _).trans (hGapDerivBound 0)
  let dX : ℝ → A := fun t => (-(dg t) / g t ^ 2) • dP t + (g t)⁻¹ • ddP t
  have hInv (t : ℝ) : (g t)⁻¹ ≤ δ⁻¹ := (inv_le_inv₀ (hg t) hδ).2 (hGap t)
  have hDiff (t : ℝ) : HasDerivAt X (dX t) t := by
    have hd := ((hGapDeriv t).inv (hg t).ne').fun_smul (hddP t)
    dsimp only [X, dX]
    exact hd.congr_deriv (add_comm _ _)
  have hXB (t : ℝ) (ht : t ∈ Ici 0) : ‖X t‖ ≤ δ⁻¹ * (D * Real.exp (-t)) := by
    dsimp [X]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hg t).le)]
    exact mul_le_mul (hInv t) (hdPDecay t ht) (norm_nonneg _) (by positivity)
  have hKB (t : ℝ) (ht : t ∈ Ici 0) : ‖K t‖ ≤ 2 * D := by
    have hd : ‖dP t‖ ≤ D := (hdPDecay t ht).trans
      (mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
    calc
      _ ≤ ‖dP t * P t‖ + ‖P t * dP t‖ := norm_sub_le _ _
      _ ≤ ‖dP t‖ * ‖P t‖ + ‖P t‖ * ‖dP t‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ _ := by nlinarith only [mul_le_mul hd (hPn t) (norm_nonneg (P t)) hD]
  have hdXB (t : ℝ) (ht : t ∈ Ici 0) :
      ‖dX t‖ ≤ (M / δ ^ 2 + δ⁻¹) * (D * Real.exp (-t)) := by
    have hsquare : δ ^ 2 ≤ g t ^ 2 := pow_le_pow_left₀ hδ.le (hGap t) _
    have hRatio : |-(dg t) / (g t) ^ 2| ≤ M / δ ^ 2 := by
      rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg (g t))]
      exact (div_le_div_of_nonneg_right (hGapDerivBound t) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left hM (by positivity) hsquare)
    dsimp [dX]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (hg t).le), add_mul]
    exact add_le_add
      (mul_le_mul hRatio (hdPDecay t ht) (norm_nonneg _) (by positivity))
      (mul_le_mul (hInv t) (hddPDecay t ht) (norm_nonneg _) (by positivity))
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
  have hdPc : Continuous dP := continuous_iff_continuousAt.mpr fun t => (hddP t).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hGapDeriv t).continuousAt
  have hKc : Continuous K := (hdPc.mul hPc).sub (hPc.mul hdPc)
  have hXc : Continuous X := (hgc.inv₀ fun t => (hg t).ne').smul hdPc
  have hdXc : Continuous dX :=
    ((hGapDerivCont.neg.div (hgc.pow 2) (fun t => pow_ne_zero _ (hg t).ne')).smul hdPc).add
      ((hgc.inv₀ fun t => (hg t).ne').smul hddPCont)
  have hRc : Continuous R := hdXc.sub (hKc.mul hXc)
  have hRint : IntegrableOn R (Ioi 0) := by
    let E := (M / δ ^ 2 + δ⁻¹) * D + (2 * D) * (δ⁻¹ * D)
    refine ((integrableOn_exp_neg_Ioi 0).const_mul E).mono'
      (hRc.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : t ∈ Ici (0 : ℝ) := mem_Ici.mpr (mem_Ioi.mp ht).le
    calc
      ‖R t‖ ≤ ‖dX t‖ + ‖K t‖ * ‖X t‖ :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_mul_le _ _) _)
      _ ≤ (M / δ ^ 2 + δ⁻¹) * (D * Real.exp (-t)) +
          (2 * D) * (δ⁻¹ * (D * Real.exp (-t))) :=
        add_le_add (hdXB t ht0)
          (mul_le_mul (hKB t ht0) (hXB t ht0) (norm_nonneg _) (by positivity))
      _ = E * Real.exp (-t) := by dsimp [E]; ring
  -- Transfer to the real-scalar comparison lemma: `H' = -i H`, `X' = i X`.
  have hsc (x : A) : ε⁻¹ • ((-Complex.I) • x) = -(c • x) := by
    rw [← Complex.coe_smul, smul_smul, ← neg_smul, hc]
    congr 1
    push_cast
    ring
  have hnI (x : A) : ‖Complex.I • x‖ = ‖x‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  let H' : ℝ → A := fun t => (-Complex.I) • H t
  let X' : ℝ → A := fun t => Complex.I • X t
  let dX' : ℝ → A := fun t => Complex.I • dX t
  have hU' (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivAt U ((ε⁻¹ • H' t) * U t) t := by
    refine (hUd t ht).congr_deriv ?_
    show -(c • (H t * U t)) = ε⁻¹ • ((-Complex.I) • H t) * U t
    rw [hsc, neg_mul, smul_mul_assoc]
  have hY' (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt Y (-(Y t * (ε⁻¹ • H' t + K t))) t := by
    refine (hYd t ht).congr_deriv ?_
    show Y t * (c • H t - K t) = -(Y t * (ε⁻¹ • ((-Complex.I) • H t) + K t))
    rw [hsc, ← mul_neg]
    congr 1
    abel
  have hX' (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) : HasDerivAt X' (dX' t) t :=
    (hDiff t).const_smul Complex.I
  have hComm' (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) : H' t * X' t - X' t * H' t = K t := by
    show (-Complex.I) • H t * (Complex.I • X t) - Complex.I • X t * ((-Complex.I) • H t) = K t
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul, neg_smul, smul_neg]
    rw [← hprim t]
  have hStart : Y 0 * U 0 = 1 := by rw [hY₀, hU₀, one_mul]
  let F : ℝ → A := fun t => Y t * (dX' t - K t * X' t) * U t
  have hFR (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : ‖F t‖ ≤ ‖R t‖ := by
    have hid : dX' t - K t * X' t = Complex.I • R t := by
      show Complex.I • dX t - K t * (Complex.I • X t) = Complex.I • (dX t - K t * X t)
      rw [mul_smul_comm, ← smul_sub]
    calc
      ‖F t‖ ≤ ‖Y t‖ * ‖dX' t - K t * X' t‖ * ‖U t‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖R t‖ * 1 := by
        rw [hid, hnI]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hYn t ht) (norm_nonneg _)) (hUn t ht)
          (norm_nonneg _) (by positivity)
      _ = ‖R t‖ := by ring
  have hInt : IntegrableOn F (Ioi 0) := by
    have hYc' : ContinuousOn Y (Ioi 0) := hYc.mono Ioi_subset_Ici_self
    have hUc' : ContinuousOn U (Ioi 0) := hUc.mono Ioi_subset_Ici_self
    have hFc : ContinuousOn F (Ioi 0) :=
      (hYc'.mul ((hdXc.const_smul Complex.I).sub
        (hKc.mul (hXc.const_smul Complex.I))).continuousOn).mul hUc'
    refine hRint.norm.mono' (hFc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hFR t (mem_Ici.mpr (mem_Ioi.mp ht).le)
  have hFRint : ∫ s in Ioi (0 : ℝ), ‖F s‖ ≤ ∫ s in Ioi (0 : ℝ), ‖R s‖ :=
    setIntegral_mono_on hInt.norm hRint.norm measurableSet_Ioi
      (fun t ht => hFR t (mem_Ici.mpr (mem_Ioi.mp ht).le))
  have hSand (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : ‖Y t * X' t * U t‖ ≤ ‖X t‖ := by
    calc
      ‖Y t * X' t * U t‖ ≤ ‖Y t‖ * ‖X' t‖ * ‖U t‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖X t‖ * 1 := by
        rw [show ‖X' t‖ = ‖X t‖ from hnI _]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hYn t ht) (norm_nonneg _)) (hUn t ht)
          (norm_nonneg _) (by positivity)
      _ = ‖X t‖ := by ring
  have hEnd : Tendsto (fun t => Y t * X' t * U t) atTop (𝓝 0) := by
    have hExp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    refine squeeze_zero_norm' ?_ (show Tendsto (fun t => δ⁻¹ * (D * Real.exp (-t))) atTop (𝓝 0)
      from by simpa using (hExp.const_mul D).const_mul δ⁻¹)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hSand t ht).trans (hXB t ht)
  have hX0 : ‖Y 0 * X' 0 * U 0‖ = ‖X 0‖ := by
    rw [hY₀, hU₀, one_mul, mul_one]
    exact hnI _
  -- Finite-time comparison by integration by parts on `[0, t]`.
  have hCancel (x : A) : ε • (ε⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  have hFinite (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      ‖Y t * U t - 1‖ ≤ ε * (‖X 0‖ + ‖X t‖ + ∫ s in Ioi (0 : ℝ), ‖R s‖) := by
    let Z : ℝ → A := fun s => Y s * X' s * U s - ε⁻¹ • (Y s * U s)
    have hZ (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : HasDerivAt Z (F s) s := by
      have h := (((hY' s hs).mul (hX' s hs)).mul (hU' s hs)).sub
        (((hY' s hs).mul (hU' s hs)).const_smul ε⁻¹)
      convert h using 1
      have hscaled : (ε⁻¹ • H' s) * X' s - X' s * (ε⁻¹ • H' s) = ε⁻¹ • K s := by
        rw [smul_mul_assoc ε⁻¹ (H' s) (X' s), mul_smul_comm ε⁻¹ (X' s) (H' s), ← smul_sub,
          hComm' s hs]
      dsimp only [F]
      simp only [Pi.mul_apply]
      have hphysical :
          -(Y s * (ε⁻¹ • H' s + K s)) * U s + Y s * ((ε⁻¹ • H' s) * U s) =
            -(Y s * K s * U s) := by noncomm_ring
      rw [hphysical, smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← hscaled]
      noncomm_ring
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hFint : IntervalIntegrable F volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).2
        (hInt.mono_set Ioc_subset_Ioi_self)
    have hFTC : (∫ s in (0 : ℝ)..t, F s) = Z t - Z 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hZ x (by rw [uIcc_of_le ht0] at hx; exact hx.1)) hFint
    have hError : Y t * U t - 1 =
        ε • ((Y t * X' t * U t - Y 0 * X' 0 * U 0) - ∫ s in (0 : ℝ)..t, F s) := by
      rw [hFTC]
      dsimp only [Z]
      simp only [smul_sub, hCancel, hStart]
      abel
    have hIntBound : ‖∫ s in (0 : ℝ)..t, F s‖ ≤ ∫ s in Ioi (0 : ℝ), ‖R s‖ := by
      rw [intervalIntegral.integral_of_le ht0]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine le_trans ?_ hFRint
      exact setIntegral_mono_set hInt.norm (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun x (hx : x ∈ Ioc (0 : ℝ) t) => Ioc_subset_Ioi_self hx)
    rw [hError, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    calc
      _ ≤ ‖Y t * X' t * U t - Y 0 * X' 0 * U 0‖ + ‖∫ s in (0 : ℝ)..t, F s‖ := norm_sub_le _ _
      _ ≤ (‖Y t * X' t * U t‖ + ‖Y 0 * X' 0 * U 0‖) + ‖∫ s in (0 : ℝ)..t, F s‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (‖X t‖ + ‖X 0‖) + ∫ s in Ioi (0 : ℝ), ‖R s‖ := by
        rw [hX0]
        exact add_le_add (add_le_add (hSand t ht) le_rfl) hIntBound
      _ = _ := by ring
  -- Leakage out of the initial band.
  have hLeak (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      ‖(1 - P t) * U t * P 0‖ ≤ ε * (‖X 0‖ + ‖X t‖ + ∫ s in Ioi (0 : ℝ), ‖R s‖) := by
    have hPY : P t * star (Y t) = star (Y t) * P 0 := by
      have h := congrArg star (hTrans t ht)
      simpa only [star_mul, hPs] using h
    have h1 : (1 - P t) * star (Y t) = star (Y t) * (1 - P 0) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hPY]
    have h2 : (1 - P 0) * P 0 = 0 := (hProj 0).one_sub_mul_self
    have hid : (1 - P t) * U t * P 0 = star (Y t) * ((1 - P 0) * (Y t * U t - 1) * P 0) := by
      calc
        (1 - P t) * U t * P 0 = (1 - P t) * (star (Y t) * Y t) * U t * P 0 := by
          rw [hYiso t ht, mul_one]
        _ = ((1 - P t) * star (Y t)) * Y t * U t * P 0 := by noncomm_ring
        _ = (star (Y t) * (1 - P 0)) * Y t * U t * P 0 := by rw [h1]
        _ = star (Y t) * ((1 - P 0) * (Y t * U t - 1) * P 0) +
            star (Y t) * ((1 - P 0) * P 0) := by noncomm_ring
        _ = _ := by rw [h2, mul_zero, add_zero]
    have hQn : ‖1 - P 0‖ ≤ 1 := IsStarProjection.norm_le _ (hProj 0).one_sub
    have hYs : ‖star (Y t)‖ ≤ 1 := by rw [norm_star]; exact hYn t ht
    rw [hid]
    refine le_trans ?_ (hFinite t ht)
    calc
      _ ≤ ‖star (Y t)‖ * (‖1 - P 0‖ * ‖Y t * U t - 1‖ * ‖P 0‖) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))) (norm_nonneg _))
      _ ≤ 1 * (1 * ‖Y t * U t - 1‖ * 1) := by
        gcongr
        · exact hPn 0
      _ = _ := by ring
  -- The incoming limit.
  obtain ⟨L, hL, hbound⟩ := gellMannLow_incoming_comparison U Y H' K X' dX' ε hε hU' hY' hX'
    hComm' hStart hInt hEnd
  refine ⟨fun t ht => ⟨Unitary.mem_iff.2 ⟨hUiso t ht, hUco t ht⟩,
    Unitary.mem_iff.2 ⟨hYiso t ht, hYco t ht⟩, hTrans t ht, hLeak t ht⟩, L, hL, ?_⟩
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  rw [hX0]
  exact add_le_add le_rfl hFRint

end Coelestis.QuantumFieldTheory
