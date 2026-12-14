import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# CE-07 · Axial dispersion with Danckwerts boundary conditions (proof)

Proofs of the statements in `CoelestisStatements/ChemicalEngineering/Danckwerts.lean`, under the
same names. Catalogue id CE-07.

**Proof sketch.**
* The roots `λ± = u(1 ± q)/(2D)` satisfy `Dλ² − uλ − k = 0` because
  `q² − 1 = 4 Da/Pe = 4kD/u²`; the profile is `A e^{λ₋x} + B e^{λ₊x}`, so it solves the ODE.
* The boundary conditions and the outlet value are direct computations with `exp_add`, using
  `u − Dλ± = u(1 ∓ q)/2`, `λ₊L = Pe(1 + q)/2`, `λ₋L = Pe(1 − q)/2`.
* The denominator `(1 + q)²e^{λ₊L} − (1 − q)²e^{λ₋L} = 4q e^{λ₊L} + (1 − q)²(e^{λ₊L} − e^{λ₋L})`
  is positive since `q ≥ 1` and `λ₊ > λ₋`.
* Plug-flow limit: `(q − 1)Pe/2 = 2Da/(q + 1) → Da` and `(1 − q)² e^{−(1+q)Pe/2} → 0`, so the
  ratio `4q / ((1 + q)² e^{(q−1)Pe/2} − (1 − q)² e^{−(q+1)Pe/2}) → 4/(4e^{Da})`.
* Uniqueness: for a solution `w` of the homogeneous problem, `(w′ − λ₋w)e^{−λ₊x}` and then
  `w e^{−λ₋x} − C e^{(λ₊−λ₋)x}/(λ₊ − λ₋)` have zero derivative on `[0, L]`, so
  `w = A e^{λ₋x} + B e^{λ₊x}` there; the two boundary conditions form a linear system for `A, B`
  whose determinant is (up to a positive factor) the denominator above, hence `A = B = 0`.
-/

namespace Coelestis.ChemicalEngineering

set_option autoImplicit false

open Real Set Filter Topology

/-- Péclet number `Pe = uL/D` (velocity `u`, reactor length `L`, axial dispersion coefficient `D`). -/
noncomputable def peclet (u L D : ℝ) : ℝ := u * L / D

/-- Damköhler number `Da = kL/u` for a first-order rate constant `k`. -/
noncomputable def damkohler (k L u : ℝ) : ℝ := k * L / u

/-- `q = √(1 + 4 Da/Pe)`. -/
noncomputable def dispersionQ (Pe Da : ℝ) : ℝ := Real.sqrt (1 + 4 * Da / Pe)

/-- Danckwerts outlet ratio
`4q e^{Pe/2} / ((1 + q)² e^{qPe/2} − (1 − q)² e^{−qPe/2})`, `q = √(1 + 4 Da/Pe)`. -/
noncomputable def danckwertsRatio (Pe Da : ℝ) : ℝ :=
  4 * dispersionQ Pe Da * Real.exp (Pe / 2) /
    ((1 + dispersionQ Pe Da) ^ 2 * Real.exp (dispersionQ Pe Da * Pe / 2)
      - (1 - dispersionQ Pe Da) ^ 2 * Real.exp (-(dispersionQ Pe Da * Pe / 2)))

/-- `q` for the dimensional parameters: `q = √(1 + 4 Da/Pe)` with `Pe = uL/D`, `Da = kL/u`. -/
noncomputable def danckwertsQ (D u k L : ℝ) : ℝ := dispersionQ (peclet u L D) (damkohler k L u)

/-- Larger characteristic root `λ₊ = u(1 + q)/(2D)` of `Dλ² − uλ − k = 0`. -/
noncomputable def rootPlus (D u k L : ℝ) : ℝ := u * (1 + danckwertsQ D u k L) / (2 * D)

/-- Smaller characteristic root `λ₋ = u(1 − q)/(2D)` of `Dλ² − uλ − k = 0`. -/
noncomputable def rootMinus (D u k L : ℝ) : ℝ := u * (1 - danckwertsQ D u k L) / (2 * D)

/-- The two-exponential steady profile
`c(x) = 2 c_in [(1 + q) e^{λ₊L + λ₋x} − (1 − q) e^{λ₋L + λ₊x}] / [(1 + q)² e^{λ₊L} − (1 − q)² e^{λ₋L}]`. -/
noncomputable def danckwertsProfile (D u k L cin : ℝ) (x : ℝ) : ℝ :=
  2 * cin * ((1 + danckwertsQ D u k L) * Real.exp (rootPlus D u k L * L + rootMinus D u k L * x)
      - (1 - danckwertsQ D u k L) * Real.exp (rootMinus D u k L * L + rootPlus D u k L * x)) /
    ((1 + danckwertsQ D u k L) ^ 2 * Real.exp (rootPlus D u k L * L)
      - (1 - danckwertsQ D u k L) ^ 2 * Real.exp (rootMinus D u k L * L))

/-! ### Auxiliary lemmas -/

private lemma danckwertsQ_sq {D u k L : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L) (hk : 0 ≤ k) :
    danckwertsQ D u k L ^ 2 = 1 + 4 * k * D / u ^ 2 := by
  unfold danckwertsQ dispersionQ peclet damkohler
  rw [Real.sq_sqrt (by positivity)]
  field_simp

private lemma one_le_danckwertsQ {D u k L : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L) (hk : 0 ≤ k) :
    1 ≤ danckwertsQ D u k L := by
  unfold danckwertsQ dispersionQ peclet damkohler
  rw [Real.le_sqrt' one_pos]
  have : 0 ≤ 4 * (k * L / u) / (u * L / D) := by positivity
  linarith

private lemma root_eq {D u k L : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L) (hk : 0 ≤ k) (r : ℝ)
    (hr : r = rootPlus D u k L ∨ r = rootMinus D u k L) : D * r ^ 2 - u * r - k = 0 := by
  have hq := danckwertsQ_sq hD hu hL hk
  rcases hr with hr | hr <;> subst hr <;> simp only [rootPlus, rootMinus] <;>
  · have hq' : danckwertsQ D u k L ^ 2 * u ^ 2 = u ^ 2 + 4 * k * D := by
      rw [hq]; field_simp
    field_simp
    linear_combination hq'

private lemma hasDerivAt_twoExp (P Q a b x : ℝ) :
    HasDerivAt (fun y => P * Real.exp (a * y) + Q * Real.exp (b * y))
      (P * a * Real.exp (a * x) + Q * b * Real.exp (b * x)) x := by
  have ha : HasDerivAt (fun y => Real.exp (a * y)) (Real.exp (a * x) * a) x := by
    simpa using ((hasDerivAt_id x).const_mul a).exp
  have hb : HasDerivAt (fun y => Real.exp (b * y)) (Real.exp (b * x) * b) x := by
    simpa using ((hasDerivAt_id x).const_mul b).exp
  convert (ha.const_mul P).add (hb.const_mul Q) using 1; ring

private lemma deriv_twoExp (P Q a b : ℝ) :
    deriv (fun y => P * Real.exp (a * y) + Q * Real.exp (b * y))
      = fun x => (P * a) * Real.exp (a * x) + (Q * b) * Real.exp (b * x) := by
  funext x; exact (hasDerivAt_twoExp P Q a b x).deriv

/-- Coefficient of `e^{λ₋x}` in the profile. -/
private noncomputable def coefMinus (D u k L cin : ℝ) : ℝ :=
  2 * cin * (1 + danckwertsQ D u k L) * Real.exp (rootPlus D u k L * L) /
    ((1 + danckwertsQ D u k L) ^ 2 * Real.exp (rootPlus D u k L * L)
      - (1 - danckwertsQ D u k L) ^ 2 * Real.exp (rootMinus D u k L * L))

/-- Coefficient of `e^{λ₊x}` in the profile. -/
private noncomputable def coefPlus (D u k L cin : ℝ) : ℝ :=
  -(2 * cin * (1 - danckwertsQ D u k L) * Real.exp (rootMinus D u k L * L)) /
    ((1 + danckwertsQ D u k L) ^ 2 * Real.exp (rootPlus D u k L * L)
      - (1 - danckwertsQ D u k L) ^ 2 * Real.exp (rootMinus D u k L * L))

private lemma profile_eq_twoExp (D u k L cin : ℝ) :
    danckwertsProfile D u k L cin = fun x =>
      coefMinus D u k L cin * Real.exp (rootMinus D u k L * x)
        + coefPlus D u k L cin * Real.exp (rootPlus D u k L * x) := by
  funext x
  unfold danckwertsProfile coefMinus coefPlus
  rw [Real.exp_add, Real.exp_add]
  ring

private lemma den_pos {D u k L : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L) (hk : 0 ≤ k) :
    0 < (1 + danckwertsQ D u k L) ^ 2 * Real.exp (rootPlus D u k L * L)
      - (1 - danckwertsQ D u k L) ^ 2 * Real.exp (rootMinus D u k L * L) := by
  have hq := one_le_danckwertsQ hD hu hL hk
  have hlt : rootMinus D u k L * L < rootPlus D u k L * L := by
    unfold rootPlus rootMinus
    apply mul_lt_mul_of_pos_right _ hL
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith
  have hE := Real.exp_lt_exp.mpr hlt
  have hE0 := Real.exp_pos (rootMinus D u k L * L)
  set q := danckwertsQ D u k L
  have : (1 + q) ^ 2 * Real.exp (rootPlus D u k L * L) - (1 - q) ^ 2 * Real.exp (rootMinus D u k L * L)
      = 4 * q * Real.exp (rootPlus D u k L * L)
        + (1 - q) ^ 2 * (Real.exp (rootPlus D u k L * L) - Real.exp (rootMinus D u k L * L)) := by
    ring
  rw [this]
  have : 0 < 4 * q * Real.exp (rootPlus D u k L * L) := by positivity
  have : 0 ≤ (1 - q) ^ 2 * (Real.exp (rootPlus D u k L * L) - Real.exp (rootMinus D u k L * L)) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

private lemma deriv_profile (D u k L cin : ℝ) :
    deriv (danckwertsProfile D u k L cin) = fun x =>
      (coefMinus D u k L cin * rootMinus D u k L) * Real.exp (rootMinus D u k L * x)
        + (coefPlus D u k L cin * rootPlus D u k L) * Real.exp (rootPlus D u k L * x) := by
  rw [profile_eq_twoExp, deriv_twoExp]

private lemma deriv_deriv_profile (D u k L cin : ℝ) :
    deriv (deriv (danckwertsProfile D u k L cin)) = fun x =>
      (coefMinus D u k L cin * rootMinus D u k L * rootMinus D u k L)
          * Real.exp (rootMinus D u k L * x)
        + (coefPlus D u k L cin * rootPlus D u k L * rootPlus D u k L)
          * Real.exp (rootPlus D u k L * x) := by
  rw [deriv_profile, deriv_twoExp]

/-! ### The profile solves the boundary-value problem -/

private lemma danckwertsProfile_differentiable (D u k L cin : ℝ) :
    Differentiable ℝ (danckwertsProfile D u k L cin) ∧
      Differentiable ℝ (deriv (danckwertsProfile D u k L cin)) := by
  constructor
  · rw [profile_eq_twoExp]
    intro x; exact (hasDerivAt_twoExp _ _ _ _ x).differentiableAt
  · rw [deriv_profile]
    intro x; exact (hasDerivAt_twoExp _ _ _ _ x).differentiableAt

/-- CE-07.1 (the profile solves the reactor equation). For `D, u, L > 0` and `k ≥ 0`, the
two-exponential profile is twice differentiable and satisfies `D c″ − u c′ − k c = 0` at every `x`
(in particular on `[0, L]`). -/
theorem danckwertsProfile_ode {D u k L cin : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L)
    (hk : 0 ≤ k) :
    Differentiable ℝ (danckwertsProfile D u k L cin) ∧
      Differentiable ℝ (deriv (danckwertsProfile D u k L cin)) ∧
      ∀ x, D * deriv (deriv (danckwertsProfile D u k L cin)) x
        - u * deriv (danckwertsProfile D u k L cin) x - k * danckwertsProfile D u k L cin x = 0 := by
  refine ⟨(danckwertsProfile_differentiable D u k L cin).1,
    (danckwertsProfile_differentiable D u k L cin).2, fun x => ?_⟩
  have hp := root_eq hD hu hL hk _ (Or.inl rfl)
  have hm := root_eq hD hu hL hk _ (Or.inr rfl)
  rw [deriv_deriv_profile, deriv_profile, profile_eq_twoExp]
  simp only
  linear_combination (coefMinus D u k L cin * Real.exp (rootMinus D u k L * x)) * hm
    + (coefPlus D u k L cin * Real.exp (rootPlus D u k L * x)) * hp

private lemma coef_mul_den (D u k L cin : ℝ) (hden : (1 + danckwertsQ D u k L) ^ 2 * Real.exp (rootPlus D u k L * L)
      - (1 - danckwertsQ D u k L) ^ 2 * Real.exp (rootMinus D u k L * L) ≠ 0) :
    coefMinus D u k L cin * ((1 + danckwertsQ D u k L) ^ 2 * Real.exp (rootPlus D u k L * L)
      - (1 - danckwertsQ D u k L) ^ 2 * Real.exp (rootMinus D u k L * L))
        = 2 * cin * (1 + danckwertsQ D u k L) * Real.exp (rootPlus D u k L * L) ∧
    coefPlus D u k L cin * ((1 + danckwertsQ D u k L) ^ 2 * Real.exp (rootPlus D u k L * L)
      - (1 - danckwertsQ D u k L) ^ 2 * Real.exp (rootMinus D u k L * L))
        = -(2 * cin * (1 - danckwertsQ D u k L) * Real.exp (rootMinus D u k L * L)) := by
  unfold coefMinus coefPlus
  exact ⟨div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden⟩

/-- CE-07.2 (Danckwerts inlet condition). The profile satisfies
`u c_in = u c(0) − D c′(0)`: the convective feed equals the convective plus dispersive flux just
inside the inlet. -/
theorem danckwertsProfile_inlet {D u k L cin : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L)
    (hk : 0 ≤ k) :
    u * cin = u * danckwertsProfile D u k L cin 0 - D * deriv (danckwertsProfile D u k L cin) 0 := by
  have hden := (den_pos hD hu hL hk).ne'
  obtain ⟨hA, hB⟩ := coef_mul_den D u k L cin hden
  rw [deriv_profile, profile_eq_twoExp]
  simp only [mul_zero, Real.exp_zero, mul_one]
  set q := danckwertsQ D u k L
  set A := coefMinus D u k L cin
  set B := coefPlus D u k L cin
  have hDm : D * rootMinus D u k L = u * (1 - q) / 2 := by
    show D * (u * (1 - q) / (2 * D)) = _; field_simp
  have hDp : D * rootPlus D u k L = u * (1 + q) / 2 := by
    show D * (u * (1 + q) / (2 * D)) = _; field_simp
  have key : A * (1 + q) + B * (1 - q) = 2 * cin := by
    apply mul_right_cancel₀ hden
    linear_combination (1 + q) * hA + (1 - q) * hB
  linear_combination (-(u / 2)) * key + A * hDm + B * hDp

/-- CE-07.3 (Danckwerts outlet condition). The profile satisfies `c′(L) = 0`. -/
theorem danckwertsProfile_outlet {D u k L cin : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L)
    (hk : 0 ≤ k) :
    deriv (danckwertsProfile D u k L cin) L = 0 := by
  have hden := (den_pos hD hu hL hk).ne'
  obtain ⟨hA, hB⟩ := coef_mul_den D u k L cin hden
  rw [deriv_profile]
  simp only
  set q := danckwertsQ D u k L
  have hr : (1 + q) * rootMinus D u k L - (1 - q) * rootPlus D u k L = 0 := by
    simp only [rootMinus, rootPlus]; ring
  apply mul_right_cancel₀ hden
  linear_combination (rootMinus D u k L * Real.exp (rootMinus D u k L * L)) * hA
    + (rootPlus D u k L * Real.exp (rootPlus D u k L * L)) * hB
    + (2 * cin * Real.exp (rootPlus D u k L * L) * Real.exp (rootMinus D u k L * L)) * hr

/-- CE-07.4 (Danckwerts–Wehner–Wilhelm outlet ratio). For `c_in ≠ 0`,
`c(L)/c_in = 4q e^{Pe/2} / ((1 + q)² e^{qPe/2} − (1 − q)² e^{−qPe/2})` with `Pe = uL/D`,
`Da = kL/u` and `q = √(1 + 4 Da/Pe)`. -/
theorem danckwertsProfile_outlet_ratio {D u k L cin : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L)
    (hk : 0 ≤ k) (hcin : cin ≠ 0) :
    danckwertsProfile D u k L cin L / cin = danckwertsRatio (peclet u L D) (damkohler k L u) := by
  have hden := (den_pos hD hu hL hk).ne'
  obtain ⟨hA, hB⟩ := coef_mul_den D u k L cin hden
  have hcL : danckwertsProfile D u k L cin L = coefMinus D u k L cin * Real.exp (rootMinus D u k L * L)
      + coefPlus D u k L cin * Real.exp (rootPlus D u k L * L) := by
    rw [profile_eq_twoExp]
  set q := danckwertsQ D u k L with hqdef
  set Pe := peclet u L D with hPe
  have hRp : rootPlus D u k L * L = Pe / 2 + q * Pe / 2 := by
    rw [hPe]; unfold rootPlus peclet; rw [← hqdef]; field_simp
  have hRm : rootMinus D u k L * L = Pe / 2 + -(q * Pe / 2) := by
    rw [hPe]; unfold rootMinus peclet; rw [← hqdef]; field_simp; ring
  unfold danckwertsRatio
  change _ = 4 * q * Real.exp (Pe / 2) /
    ((1 + q) ^ 2 * Real.exp (q * Pe / 2) - (1 - q) ^ 2 * Real.exp (-(q * Pe / 2)))
  rw [hRp, hRm, Real.exp_add, Real.exp_add] at hA hB hden hcL
  set E := Real.exp (Pe / 2)
  set Eq := Real.exp (q * Pe / 2)
  set Ei := Real.exp (-(q * Pe / 2))
  have hE : E ≠ 0 := (Real.exp_pos _).ne'
  have hx : Eq * Ei = 1 := by simp only [Eq, Ei]; rw [← Real.exp_add]; simp
  have hden2 : (1 + q) ^ 2 * Eq - (1 - q) ^ 2 * Ei ≠ 0 := by
    intro h; apply hden; linear_combination E * h
  rw [div_eq_div_iff hcin hden2]
  apply mul_left_cancel₀ hE
  linear_combination (E * Ei) * hA + (E * Eq) * hB
    + ((1 + q) ^ 2 * E * Eq - (1 - q) ^ 2 * E * Ei) * hcL
    + (4 * q * cin * E ^ 2) * hx

/-! ### Plug-flow limit -/

/-- CE-07.5 (plug-flow limit). For fixed `Da`, the outlet ratio tends to `e^{−Da}`, the
first-order plug-flow conversion, as `Pe → ∞`. -/
theorem danckwertsRatio_tendsto_plugFlow (Da : ℝ) :
    Tendsto (fun Pe => danckwertsRatio Pe Da) atTop (𝓝 (Real.exp (-Da))) := by
  set q : ℝ → ℝ := fun Pe => dispersionQ Pe Da with hqdef
  -- q → 1
  have h0 : Tendsto (fun Pe : ℝ => 1 + 4 * Da / Pe) atTop (𝓝 1) := by
    have : Tendsto (fun Pe : ℝ => 4 * Da / Pe) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using this.const_add 1
  have hq1 : Tendsto q atTop (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp h0
    simpa [hqdef, dispersionQ, Function.comp_def] using this
  -- eventually the radicand is positive and q² = 1 + 4Da/Pe
  have hev : ∀ᶠ Pe in atTop, 0 < Pe ∧ 0 ≤ 1 + 4 * Da / Pe := by
    exact (eventually_gt_atTop 0).and ((h0.eventually (lt_mem_nhds one_pos)).mono fun _ h => h.le)
  -- rewrite the ratio eventually
  have hform : ∀ᶠ Pe in atTop, danckwertsRatio Pe Da =
      4 * q Pe / ((1 + q Pe) ^ 2 * Real.exp (2 * Da / (q Pe + 1))
        - (1 - q Pe) ^ 2 * Real.exp (-((q Pe + 1) * Pe / 2))) := by
    filter_upwards [hev] with Pe ⟨hPe, hrad⟩
    have hq0 : 0 ≤ q Pe := Real.sqrt_nonneg _
    have hsq : q Pe ^ 2 = 1 + 4 * Da / Pe := Real.sq_sqrt hrad
    have hq1' : q Pe + 1 ≠ 0 := by linarith
    have hexp1 : (q Pe - 1) * Pe / 2 = 2 * Da / (q Pe + 1) := by
      field_simp
      have : q Pe ^ 2 * Pe = Pe + 4 * Da := by rw [hsq]; field_simp
      linear_combination this
    unfold danckwertsRatio
    change 4 * q Pe * Real.exp (Pe / 2) /
      ((1 + q Pe) ^ 2 * Real.exp (q Pe * Pe / 2) - (1 - q Pe) ^ 2 * Real.exp (-(q Pe * Pe / 2))) = _
    rw [← hexp1]
    have e1 : Real.exp (q Pe * Pe / 2) = Real.exp (Pe / 2) * Real.exp ((q Pe - 1) * Pe / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(q Pe * Pe / 2)) = Real.exp (Pe / 2) * Real.exp (-((q Pe + 1) * Pe / 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e1, e2]
    have hE := (Real.exp_pos (Pe / 2)).ne'
    rw [show (1 + q Pe) ^ 2 * (Real.exp (Pe / 2) * Real.exp ((q Pe - 1) * Pe / 2))
        - (1 - q Pe) ^ 2 * (Real.exp (Pe / 2) * Real.exp (-((q Pe + 1) * Pe / 2)))
        = Real.exp (Pe / 2) * ((1 + q Pe) ^ 2 * Real.exp ((q Pe - 1) * Pe / 2)
          - (1 - q Pe) ^ 2 * Real.exp (-((q Pe + 1) * Pe / 2))) by ring]
    rw [mul_comm (4 * q Pe) (Real.exp (Pe / 2)), mul_div_mul_left _ _ hE]
  refine Tendsto.congr' (EventuallyEq.symm hform) ?_
  -- limits of the pieces
  have hexpA : Tendsto (fun Pe => Real.exp (2 * Da / (q Pe + 1))) atTop (𝓝 (Real.exp Da)) := by
    have : Tendsto (fun Pe => 2 * Da / (q Pe + 1)) atTop (𝓝 (2 * Da / (1 + 1))) :=
      tendsto_const_nhds.div (hq1.add_const 1) (by norm_num)
    have h2 : 2 * Da / (1 + 1) = Da := by ring
    rw [h2] at this
    exact (Real.continuous_exp.tendsto Da).comp this
  have hexpB : Tendsto (fun Pe => Real.exp (-((q Pe + 1) * Pe / 2))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_neg_atTop_nhds_zero.comp
    apply tendsto_atTop_mono' atTop (f₁ := fun Pe => Pe / 2)
    · filter_upwards [eventually_ge_atTop 0] with Pe hPe
      have hq0 : 0 ≤ q Pe := Real.sqrt_nonneg _
      nlinarith
    · exact tendsto_id.atTop_div_const (by norm_num)
  have hden : Tendsto (fun Pe => (1 + q Pe) ^ 2 * Real.exp (2 * Da / (q Pe + 1))
      - (1 - q Pe) ^ 2 * Real.exp (-((q Pe + 1) * Pe / 2))) atTop
      (𝓝 ((1 + 1) ^ 2 * Real.exp Da - (1 - 1) ^ 2 * 0)) :=
    ((((tendsto_const_nhds.add hq1).pow 2).mul hexpA)).sub
      (((tendsto_const_nhds.sub hq1).pow 2).mul hexpB)
  have hnum : Tendsto (fun Pe => 4 * q Pe) atTop (𝓝 (4 * 1)) := hq1.const_mul 4
  have hlim := hnum.div hden (by have := Real.exp_pos Da; norm_num)
  convert hlim using 2
  rw [Real.exp_neg]; field_simp; norm_num

/-- CE-07.6 (plug-flow limit in the dispersion coefficient). With `u, L > 0` and `k` fixed, the outlet
ratio `danckwertsRatio (uL/D) (kL/u)` tends to `e^{−kL/u}` as `D → 0⁺`. -/
theorem danckwerts_tendsto_plugFlow_dispersion {u k L : ℝ} (hu : 0 < u) (hL : 0 < L) :
    Tendsto (fun D => danckwertsRatio (peclet u L D) (damkohler k L u)) (𝓝[>] 0)
      (𝓝 (Real.exp (-(k * L / u)))) := by
  have hPe : Tendsto (fun D => peclet u L D) (𝓝[>] 0) atTop := by
    unfold peclet
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  exact (danckwertsRatio_tendsto_plugFlow (damkohler k L u)).comp hPe

/-! ### Uniqueness -/

private lemma const_on_Icc {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hf : ∀ x ∈ Icc 0 L, HasDerivAt f 0 x) :
    ∀ x ∈ Icc 0 L, f x = f 0 := by
  apply constant_of_derivWithin_zero
  · intro x hx; exact (hf x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    exact (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hL x (Ico_subset_Icc_self hx))

/-- A solution of `w″ − (a + b)w′ + ab w = 0` on `[0, L]` is `A e^{ax} + B e^{bx}` there,
with `w′ = aA e^{ax} + bB e^{bx}`. -/
private lemma twoExp_rep {w : ℝ → ℝ} {a b L : ℝ} (hab : a ≠ b) (hL : 0 < L)
    (hw : Differentiable ℝ w) (hw' : Differentiable ℝ (deriv w))
    (hode : ∀ x ∈ Icc 0 L,
      deriv (deriv w) x - (a + b) * deriv w x + a * b * w x = 0) :
    ∃ A B : ℝ, ∀ x ∈ Icc 0 L, w x = A * Real.exp (a * x) + B * Real.exp (b * x) ∧
      deriv w x = A * a * Real.exp (a * x) + B * b * Real.exp (b * x) := by
  set C := deriv w 0 - a * w 0
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  -- step 1: (w' - a w) e^{-bx} is constant
  have hg : ∀ x ∈ Icc 0 L, deriv w x - a * w x = C * Real.exp (b * x) := by
    have hd : ∀ x ∈ Icc 0 L, HasDerivAt (fun y => (deriv w y - a * w y) * Real.exp (-b * y)) 0 x := by
      intro x hx
      have h1 : HasDerivAt (fun y => deriv w y - a * w y)
          (deriv (deriv w) x - a * deriv w x) x :=
        (hw' x).hasDerivAt.sub ((hw x).hasDerivAt.const_mul a)
      have h2 : HasDerivAt (fun y => Real.exp (-b * y)) (Real.exp (-b * x) * (-b)) x := by
        simpa using ((hasDerivAt_id x).const_mul (-b)).exp
      convert h1.mul h2 using 1
      have := hode x hx
      linear_combination (-Real.exp (-b * x)) * this
    intro x hx
    have := const_on_Icc hL hd x hx
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    have hE : Real.exp (-b * x) * Real.exp (b * x) = 1 := by rw [← Real.exp_add]; simp
    calc deriv w x - a * w x
        = (deriv w x - a * w x) * Real.exp (-b * x) * Real.exp (b * x) := by
          rw [mul_assoc, hE, mul_one]
      _ = C * Real.exp (b * x) := by rw [this]
  -- step 2: w e^{-ax} - C/(b-a) e^{(b-a)x} is constant
  have hh : ∀ x ∈ Icc 0 L, w x * Real.exp (-a * x) - C / (b - a) * Real.exp ((b - a) * x)
      = w 0 - C / (b - a) := by
    have hd : ∀ x ∈ Icc 0 L, HasDerivAt
        (fun y => w y * Real.exp (-a * y) - C / (b - a) * Real.exp ((b - a) * y)) 0 x := by
      intro x hx
      have h2 : HasDerivAt (fun y => Real.exp (-a * y)) (Real.exp (-a * x) * (-a)) x := by
        simpa using ((hasDerivAt_id x).const_mul (-a)).exp
      have h3 : HasDerivAt (fun y => Real.exp ((b - a) * y)) (Real.exp ((b - a) * x) * (b - a)) x := by
        simpa using ((hasDerivAt_id x).const_mul (b - a)).exp
      convert ((hw x).hasDerivAt.mul h2).sub (h3.const_mul (C / (b - a))) using 1
      have hgx := hg x hx
      have he : Real.exp (b * x) * Real.exp (-a * x) = Real.exp ((b - a) * x) := by
        rw [← Real.exp_add]; ring_nf
      have hC : C / (b - a) * (b - a) = C := div_mul_cancel₀ _ hba
      linear_combination (-Real.exp (-a * x)) * hgx - C * he + Real.exp ((b - a) * x) * hC
    intro x hx
    have := const_on_Icc hL hd x hx
    simpa using this
  refine ⟨w 0 - C / (b - a), C / (b - a), fun x hx => ?_⟩
  have hhx := hh x hx
  have hgx := hg x hx
  have hE : Real.exp (-a * x) * Real.exp (a * x) = 1 := by rw [← Real.exp_add]; simp
  have he : Real.exp ((b - a) * x) * Real.exp (a * x) = Real.exp (b * x) := by
    rw [← Real.exp_add]; ring_nf
  have hwx : w x = (w 0 - C / (b - a)) * Real.exp (a * x) + C / (b - a) * Real.exp (b * x) := by
    linear_combination Real.exp (a * x) * hhx - w x * hE + C / (b - a) * he
  refine ⟨hwx, ?_⟩
  have : deriv w x = a * w x + C * Real.exp (b * x) := by linarith
  have hC : C / (b - a) * (b - a) = C := div_mul_cancel₀ _ hba
  rw [this, hwx]
  linear_combination (-Real.exp (b * x)) * hC

/-- CE-07.7 (uniqueness). For `D, u, L > 0` and `k ≥ 0`, any `c` that is differentiable with a
differentiable derivative on `ℝ`, satisfies `D c″ − u c′ − k c = 0` on `[0, L]` and both Danckwerts
conditions, coincides with the two-exponential profile on `[0, L]`. -/
theorem danckwerts_unique {D u k L cin : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L) (hk : 0 ≤ k)
    {c : ℝ → ℝ} (hc : Differentiable ℝ c) (hc' : Differentiable ℝ (deriv c))
    (hode : ∀ x ∈ Icc 0 L, D * deriv (deriv c) x - u * deriv c x - k * c x = 0)
    (hin : u * cin = u * c 0 - D * deriv c 0) (hout : deriv c L = 0) :
    ∀ x ∈ Icc 0 L, c x = danckwertsProfile D u k L cin x := by
  set p := danckwertsProfile D u k L cin
  set w := fun x => c x - p x with hwdef
  set a := rootMinus D u k L
  set b := rootPlus D u k L
  set q := danckwertsQ D u k L with hqdef
  have hq1 := one_le_danckwertsQ hD hu hL hk
  obtain ⟨hp, hp'⟩ := danckwertsProfile_differentiable D u k L cin
  have hdw : deriv w = fun x => deriv c x - deriv p x := by
    funext x; exact deriv_sub (hc x) (hp x)
  have hw : Differentiable ℝ w := hc.sub hp
  have hw' : Differentiable ℝ (deriv w) := by rw [hdw]; exact hc'.sub hp'
  have hddw : deriv (deriv w) = fun x => deriv (deriv c) x - deriv (deriv p) x := by
    rw [hdw]; funext x; exact deriv_sub (hc' x) (hp' x)
  have hab : a ≠ b := by
    simp only [a, b, rootMinus, rootPlus]
    intro h
    field_simp at h
    nlinarith
  have hsum : a + b = u / D := by
    simp only [a, b, rootMinus, rootPlus]; field_simp; ring
  have hprod : a * b = -k / D := by
    have hq2 := danckwertsQ_sq hD hu hL hk
    rw [← hqdef] at hq2
    have h1 : a * b = u ^ 2 * (1 - q ^ 2) / (4 * D ^ 2) := by
      show u * (1 - q) / (2 * D) * (u * (1 + q) / (2 * D)) = _
      field_simp; ring
    rw [h1, hq2]
    field_simp
    ring
  have hodew : ∀ x ∈ Icc 0 L,
      deriv (deriv w) x - (a + b) * deriv w x + a * b * w x = 0 := by
    intro x hx
    have h1 := hode x hx
    have h2 := (danckwertsProfile_ode (cin := cin) hD hu hL hk).2.2 x
    rw [hddw, hdw, hsum, hprod]
    simp only [w]
    apply mul_left_cancel₀ hD.ne'
    field_simp
    linear_combination h1 - h2
  obtain ⟨A, B, hrep⟩ := twoExp_rep hab hL hw hw' hodew
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLm : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  obtain ⟨hw0, hdw0⟩ := hrep 0 h0
  obtain ⟨-, hdwL⟩ := hrep L hLm
  simp only [mul_zero, Real.exp_zero, mul_one] at hw0 hdw0
  have hin0 : u * w 0 - D * deriv w 0 = 0 := by
    have : u * cin = u * p 0 - D * deriv p 0 := danckwertsProfile_inlet hD hu hL hk
    rw [hdw]; simp only [w]
    linear_combination this - hin
  have hout0 : deriv w L = 0 := by
    have : deriv p L = 0 := danckwertsProfile_outlet hD hu hL hk
    rw [hdw]; simp only; rw [hout, this]; ring
  have hDa : D * a = u * (1 - q) / 2 := by
    show D * (u * (1 - q) / (2 * D)) = _; field_simp
  have hDb : D * b = u * (1 + q) / 2 := by
    show D * (u * (1 + q) / (2 * D)) = _; field_simp
  have ha : a = u * (1 - q) / (2 * D) := rfl
  have hb : b = u * (1 + q) / (2 * D) := rfl
  have e1 : A * (1 + q) + B * (1 - q) = 0 := by
    have hu2 : u / 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hu2
    rw [hw0, hdw0] at hin0
    linear_combination hin0 + A * hDa + B * hDb
  have e2 : A * (1 - q) * Real.exp (a * L) + B * (1 + q) * Real.exp (b * L) = 0 := by
    have hu2 : u / (2 * D) ≠ 0 := by positivity
    apply mul_left_cancel₀ hu2
    rw [hdwL] at hout0
    linear_combination hout0 - A * Real.exp (a * L) * ha - B * Real.exp (b * L) * hb
  have hden := (den_pos hD hu hL hk).ne'
  rw [← hqdef] at hden
  have hA0 : A = 0 := by
    have : A * ((1 + q) ^ 2 * Real.exp (b * L) - (1 - q) ^ 2 * Real.exp (a * L)) = 0 := by
      linear_combination (1 + q) * Real.exp (b * L) * e1 - (1 - q) * e2
    exact (mul_eq_zero.mp this).resolve_right hden
  have hB0 : B = 0 := by
    have : B * ((1 + q) ^ 2 * Real.exp (b * L) - (1 - q) ^ 2 * Real.exp (a * L)) = 0 := by
      linear_combination (1 + q) * e2 - (1 - q) * Real.exp (a * L) * e1
    exact (mul_eq_zero.mp this).resolve_right hden
  intro x hx
  have := (hrep x hx).1
  rw [hA0, hB0] at this
  simp only [w] at this
  linarith

end Coelestis.ChemicalEngineering
