import Coelestis.Plasma.GradShafranovCartesian

/-!
# PL-29 · Smooth cylindrical-axis extension of the Grad–Shafranov field

Write the meridional flux as `ψ(R,Z) = ψ₀ + R² u(R²,Z)`, and take the
toroidal flux profile `F(ψ) = (ψ - ψ₀) g(ψ)`. These forms explicitly
cancel the apparent radial denominators in the Cartesian field when
`R > 0`. With `u` of class C² and `g` of class C¹, the resulting
Cartesian field is C¹ across the geometric axis. Its restriction and
curl agree with the existing positive-radius field and curl.

On the axis the field and its curl are axial, with components
`2u(0,Z)` and `2u(0,Z)g(ψ₀)` respectively. The pressure gradient of
a differentiable flux profile is zero there. This checks pointwise
force balance on the axis for the regular field, without imposing a
desingularized scalar equation there or constructing global equilibria.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Topology Set

namespace Coelestis.Plasma

/-- Squared radial and axial coordinates of a Cartesian point. -/
def gsSquaredCoords (x : Fin 3 → ℝ) : ℝ × ℝ :=
  (x 0 ^ 2 + x 1 ^ 2, x 2)

/-- Meridional flux with constant value on the geometric axis. -/
def gsSquaredFlux (ψ₀ : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ψ₀ + q.1 ^ 2 * u (q.1 ^ 2, q.2)

/-- Toroidal flux profile that vanishes at the axial flux value. -/
def gsAxisToroidalProfile (ψ₀ : ℝ) (g : ℝ → ℝ) (ψ : ℝ) : ℝ :=
  (ψ - ψ₀) * g ψ

/-- Cartesian field written without inverse powers of the radius. -/
noncomputable def gsAxisRegularField (ψ₀ : ℝ) (u : ℝ × ℝ → ℝ) (g : ℝ → ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let q := gsSquaredCoords x
  let T := u q * g (ψ₀ + q.1 * u q)
  ![-fluxDerivZ u q * x 0 - T * x 1,
    -fluxDerivZ u q * x 1 + T * x 0,
    2 * (u q + q.1 * fluxDerivR u q)]

private theorem gs_partial_profiles_contDiff (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (fluxDerivR u) ∧ ContDiff ℝ 1 (fluxDerivZ u) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  exact ⟨hd.clm_apply contDiff_const, hd.clm_apply contDiff_const⟩

private theorem gs_squared_flux_derivatives (ψ₀ : ℝ) (u : ℝ × ℝ → ℝ)
    (hu : Differentiable ℝ u) (R z : ℝ) :
    fluxDerivR (gsSquaredFlux ψ₀ u) (R, z) =
      2 * R * (u (R ^ 2, z) + R ^ 2 * fluxDerivR u (R ^ 2, z)) ∧
    fluxDerivZ (gsSquaredFlux ψ₀ u) (R, z) = R ^ 2 * fluxDerivZ u (R ^ 2, z) := by
  have hψ : Differentiable ℝ (gsSquaredFlux ψ₀ u) := by
    unfold gsSquaredFlux
    fun_prop
  have hRpath : HasDerivAt (fun t : ℝ => (t, z)) ((1 : ℝ), (0 : ℝ)) R :=
    (hasDerivAt_id R).prodMk (hasDerivAt_const R z)
  have hZpath : HasDerivAt (fun t : ℝ => (R, t)) ((0 : ℝ), (1 : ℝ)) z :=
    (hasDerivAt_const z R).prodMk (hasDerivAt_id z)
  have hDerR := (hψ (R, z)).hasFDerivAt.comp_hasDerivAt R hRpath
  have hDerZ := (hψ (R, z)).hasFDerivAt.comp_hasDerivAt z hZpath
  have hqR : HasDerivAt (fun t : ℝ => (t ^ 2, z)) ((2 * R : ℝ), (0 : ℝ)) R :=
    ((hasDerivAt_pow 2 R).congr_deriv (by ring)).prodMk (hasDerivAt_const R z)
  have hqZ : HasDerivAt (fun t : ℝ => (R ^ 2, t)) ((0 : ℝ), (1 : ℝ)) z :=
    (hasDerivAt_const z (R ^ 2)).prodMk (hasDerivAt_id z)
  have huR := (hu (R ^ 2, z)).hasFDerivAt.comp_hasDerivAt R hqR
  have huZ := (hu (R ^ 2, z)).hasFDerivAt.comp_hasDerivAt z hqZ
  have hList : (((2 * R : ℝ), (0 : ℝ)) : ℝ × ℝ) = (2 * R) • ((1 : ℝ), (0 : ℝ)) := by
    simp
  rw [hList, map_smul, smul_eq_mul] at huR
  have hValR := ((hasDerivAt_pow 2 R).mul huR).const_add ψ₀
  have hValZ := (huZ.const_mul (R ^ 2)).const_add ψ₀
  simp only [Pi.mul_apply, Function.comp_apply] at hValR hValZ
  constructor
  · change fderiv ℝ (gsSquaredFlux ψ₀ u) (R, z) (1, 0) = _
    rw [← hDerR.deriv]
    change deriv (fun t : ℝ => ψ₀ + t ^ 2 * u (t ^ 2, z)) R = _
    rw [hValR.deriv]
    unfold fluxDerivR
    ring
  · change fderiv ℝ (gsSquaredFlux ψ₀ u) (R, z) (0, 1) = _
    rw [← hDerZ.deriv]
    change deriv (fun t : ℝ => ψ₀ + R ^ 2 * u (R ^ 2, t)) z = _
    rw [hValZ.deriv]
    rfl

private theorem gs_axis_field_off_axis (ψ₀ : ℝ) (u : ℝ × ℝ → ℝ) (g : ℝ → ℝ)
    (hu : Differentiable ℝ u) (x : Fin 3 → ℝ) (hR : 0 < cylRadius x) :
    gsAxisRegularField ψ₀ u g x =
      axisymField (gsSquaredFlux ψ₀ u) (gsAxisToroidalProfile ψ₀ g) x := by
  let R := cylRadius x
  have hRpos : 0 < R := hR
  have hsq : R ^ 2 = (gsSquaredCoords x).1 := Real.sq_sqrt (by positivity)
  have hcoord : (R ^ 2, x 2) = gsSquaredCoords x := Prod.ext hsq rfl
  obtain ⟨hDR, hDZ⟩ := gs_squared_flux_derivatives ψ₀ u hu R (x 2)
  have hValue : gsSquaredFlux ψ₀ u (R, x 2) =
      ψ₀ + R ^ 2 * u (gsSquaredCoords x) := by
    unfold gsSquaredFlux
    rw [hcoord]
  rw [hcoord] at hDR hDZ
  have hsq' : (gsSquaredCoords x).1 = R ^ 2 := hsq.symm
  ext i
  fin_cases i
  · change -fluxDerivZ u (gsSquaredCoords x) * x 0 -
        u (gsSquaredCoords x) * g (ψ₀ + (gsSquaredCoords x).1 * u (gsSquaredCoords x)) * x 1 =
      (-fluxDerivZ (gsSquaredFlux ψ₀ u) (R, x 2) * x 0 -
        (gsSquaredFlux ψ₀ u (R, x 2) - ψ₀) * g (gsSquaredFlux ψ₀ u (R, x 2)) * x 1) / R ^ 2
    rw [hDZ, hValue, hsq']
    field_simp [hRpos.ne']
    ring
  · change -fluxDerivZ u (gsSquaredCoords x) * x 1 +
        u (gsSquaredCoords x) * g (ψ₀ + (gsSquaredCoords x).1 * u (gsSquaredCoords x)) * x 0 =
      (-fluxDerivZ (gsSquaredFlux ψ₀ u) (R, x 2) * x 1 +
        (gsSquaredFlux ψ₀ u (R, x 2) - ψ₀) * g (gsSquaredFlux ψ₀ u (R, x 2)) * x 0) / R ^ 2
    rw [hDZ, hValue, hsq']
    field_simp [hRpos.ne']
    ring
  · change 2 * (u (gsSquaredCoords x) + (gsSquaredCoords x).1 * fluxDerivR u (gsSquaredCoords x)) =
      fluxDerivR (gsSquaredFlux ψ₀ u) (R, x 2) / R
    rw [hDR, hsq']
    field_simp [hRpos.ne']

private theorem gs_axis_squared_horizontal_deriv (f : ℝ × ℝ → ℝ)
    (hf : Differentiable ℝ f) (z : ℝ) :
    HasDerivAt (fun t : ℝ => f (t ^ 2, z)) 0 0 := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have h := (hf ((0 : ℝ) ^ 2, z)).hasFDerivAt.comp_hasDerivAt 0
    (hsq.prodMk (hasDerivAt_const 0 z))
  change HasDerivAt (fun t : ℝ => f (t ^ 2, z))
    (fderiv ℝ f ((0 : ℝ) ^ 2, z) (0 : ℝ × ℝ)) 0 at h
  simpa using h

private theorem gs_coords_update_axis (x : Fin 3 → ℝ) (hx : x 0 = 0) (hy : x 1 = 0)
    (t : ℝ) :
    gsSquaredCoords (Function.update x 0 t) = (t ^ 2, x 2) ∧
    gsSquaredCoords (Function.update x 1 t) = (t ^ 2, x 2) ∧
    gsSquaredCoords (Function.update x 2 t) = (0, t) := by
  norm_num [gsSquaredCoords, Function.update, hx, hy]

/-- The denominator-free field is globally C¹ under the squared-radius hypotheses. -/
theorem gradShafranov_axis_field_contDiff (ψ₀ : ℝ) (u : ℝ × ℝ → ℝ) (g : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (gsAxisRegularField ψ₀ u g) := by
  have hU : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  obtain ⟨hR, hZ⟩ := gs_partial_profiles_contDiff u hu
  have hq : ContDiff ℝ 1 gsSquaredCoords := by
    unfold gsSquaredCoords
    fun_prop
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun x =>
      -fluxDerivZ u (gsSquaredCoords x) * x 0 -
        u (gsSquaredCoords x) * g (ψ₀ + (gsSquaredCoords x).1 * u (gsSquaredCoords x)) * x 1)
    fun_prop
  · change ContDiff ℝ 1 (fun x =>
      -fluxDerivZ u (gsSquaredCoords x) * x 1 +
        u (gsSquaredCoords x) * g (ψ₀ + (gsSquaredCoords x).1 * u (gsSquaredCoords x)) * x 0)
    fun_prop
  · change ContDiff ℝ 1 (fun x =>
      2 * (u (gsSquaredCoords x) + (gsSquaredCoords x).1 * fluxDerivR u (gsSquaredCoords x)))
    fun_prop

/-- Off the axis the regularized field and its curl are those of the
positive-radius Cartesian model. -/
theorem gradShafranov_axis_off_axis_agreement (ψ₀ : ℝ) (u : ℝ × ℝ → ℝ) (g : ℝ → ℝ)
    (hu : Differentiable ℝ u) (x : Fin 3 → ℝ) (hR : 0 < cylRadius x) :
    gsAxisRegularField ψ₀ u g x =
      axisymField (gsSquaredFlux ψ₀ u) (gsAxisToroidalProfile ψ₀ g) x ∧
    partialCurl3 (gsAxisRegularField ψ₀ u g) x =
      partialCurl3 (axisymField (gsSquaredFlux ψ₀ u) (gsAxisToroidalProfile ψ₀ g)) x := by
  have hPoint := gs_axis_field_off_axis ψ₀ u g hu x hR
  refine ⟨hPoint, ?_⟩
  have hRadius : Continuous cylRadius := by
    unfold cylRadius
    fun_prop
  have hEq : gsAxisRegularField ψ₀ u g =ᶠ[𝓝 x]
      axisymField (gsSquaredFlux ψ₀ u) (gsAxisToroidalProfile ψ₀ g) := by
    filter_upwards [hRadius.continuousAt (x := x).eventually (lt_mem_nhds hR)] with y hy
    exact gs_axis_field_off_axis ψ₀ u g hu y hy
  have hDeriv (i j : Fin 3) :
      partialDeriv3 (fun y => gsAxisRegularField ψ₀ u g y i) x j =
        partialDeriv3 (fun y => axisymField (gsSquaredFlux ψ₀ u) (gsAxisToroidalProfile ψ₀ g) y i) x j := by
    have hPair : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
    have hUpd : Continuous (fun q : (Fin 3 → ℝ) × ℝ => Function.update q.1 j q.2) :=
      continuous_update j
    have hUpdate : Continuous (fun t : ℝ => Function.update x j t) :=
      hUpd.comp hPair
    have hMap : Tendsto (fun t : ℝ => Function.update x j t) (𝓝 (x j)) (𝓝 x) := by
      simpa only [Function.update_eq_self] using (hUpdate.continuousAt (x := x j)).tendsto
    exact ((hEq.comp_tendsto hMap).fun_comp (fun z => z i)).deriv_eq
  simp only [partialCurl3, hDeriv]

/-- The field and its curl have nonsingular, purely axial values. -/
theorem gradShafranov_axis_field_and_curl (ψ₀ : ℝ) (u : ℝ × ℝ → ℝ) (g : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (x : Fin 3 → ℝ)
    (hx : x 0 = 0) (hy : x 1 = 0) :
    gsAxisRegularField ψ₀ u g x = ![0, 0, 2 * u (0, x 2)] ∧
    partialCurl3 (gsAxisRegularField ψ₀ u g) x = ![0, 0, 2 * u (0, x 2) * g ψ₀] := by
  have hField : gsAxisRegularField ψ₀ u g x = ![0, 0, 2 * u (0, x 2)] := by
    ext i
    fin_cases i <;> simp [gsAxisRegularField, gsSquaredCoords, hx, hy]
  refine ⟨hField, ?_⟩
  obtain ⟨hR, _⟩ := gs_partial_profiles_contDiff u hu
  let T (q : ℝ × ℝ) := u q * g (ψ₀ + q.1 * u q)
  let Z (q : ℝ × ℝ) := 2 * (u q + q.1 * fluxDerivR u q)
  have hU : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hG : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hDs : Differentiable ℝ (fluxDerivR u) := hR.differentiable one_ne_zero
  have hTd : Differentiable ℝ T := by unfold T; fun_prop
  have hZd : Differentiable ℝ Z := by unfold Z; fun_prop
  have hT := gs_axis_squared_horizontal_deriv T hTd (x 2)
  have hZ := gs_axis_squared_horizontal_deriv Z hZd (x 2)
  have hPlus : HasDerivAt (fun t => T (t ^ 2, x 2) * t) (T (0, x 2)) 0 := by
    simpa [Pi.mul_def] using hT.mul (hasDerivAt_id (0 : ℝ))
  have hMinus : HasDerivAt (fun t => -(T (t ^ 2, x 2) * t)) (-T (0, x 2)) 0 :=
    hPlus.neg
  have b21 : partialDeriv3 (fun y => gsAxisRegularField ψ₀ u g y 2) x 1 = 0 := by
    have he : (fun t => gsAxisRegularField ψ₀ u g (Function.update x 1 t) 2) =
        fun t => Z (t ^ 2, x 2) := by
      funext t
      simp [gsAxisRegularField, (gs_coords_update_axis x hx hy t).2.1, Z]
    rw [partialDeriv3, hy, he, hZ.deriv]
  have b20 : partialDeriv3 (fun y => gsAxisRegularField ψ₀ u g y 2) x 0 = 0 := by
    have he : (fun t => gsAxisRegularField ψ₀ u g (Function.update x 0 t) 2) =
        fun t => Z (t ^ 2, x 2) := by
      funext t
      simp [gsAxisRegularField, (gs_coords_update_axis x hx hy t).1, Z]
    rw [partialDeriv3, hx, he, hZ.deriv]
  have b12 : partialDeriv3 (fun y => gsAxisRegularField ψ₀ u g y 1) x 2 = 0 := by
    unfold partialDeriv3
    have he : (fun t => gsAxisRegularField ψ₀ u g (Function.update x 2 t) 1) = fun _ => 0 := by
      funext t
      simp [gsAxisRegularField, Function.update, hx, hy]
    simp [he]
  have b02 : partialDeriv3 (fun y => gsAxisRegularField ψ₀ u g y 0) x 2 = 0 := by
    unfold partialDeriv3
    have he : (fun t => gsAxisRegularField ψ₀ u g (Function.update x 2 t) 0) = fun _ => 0 := by
      funext t
      simp [gsAxisRegularField, Function.update, hx, hy]
    simp [he]
  have b10 : partialDeriv3 (fun y => gsAxisRegularField ψ₀ u g y 1) x 0 = T (0, x 2) := by
    unfold partialDeriv3
    rw [hx, ← hPlus.deriv]
    congr 1
    funext t
    simp [gsAxisRegularField, (gs_coords_update_axis x hx hy t).1, Function.update, T, hy]
  have b01 : partialDeriv3 (fun y => gsAxisRegularField ψ₀ u g y 0) x 1 = -T (0, x 2) := by
    unfold partialDeriv3
    rw [hy, ← hMinus.deriv]
    congr 1
    funext t
    simp [gsAxisRegularField, (gs_coords_update_axis x hx hy t).2.1, Function.update, T, hx]
  unfold partialCurl3
  rw [b21, b20, b12, b02, b10, b01]
  ext i
  fin_cases i
  · simp
  · simp
  · simp [T]
    ring

/-- The classical Cartesian force balance holds pointwise on the geometric
axis for the regular field and a differentiable pressure flux profile. -/
theorem gradShafranov_axis_force_balance (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hp : Differentiable ℝ p)
    (x : Fin 3 → ℝ) (hx : x 0 = 0) (hy : x 1 = 0) :
    ∀ i, crossProduct (μ⁻¹ • partialCurl3 (gsAxisRegularField ψ₀ u g) x)
      (gsAxisRegularField ψ₀ u g x) i =
      partialDeriv3 (fun y => p (ψ₀ + (gsSquaredCoords y).1 * u (gsSquaredCoords y))) x i := by
  obtain ⟨hB, hCurl⟩ := gradShafranov_axis_field_and_curl ψ₀ u g hu hg x hx hy
  let Q (q : ℝ × ℝ) := p (ψ₀ + q.1 * u q)
  have hU : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hQ : Differentiable ℝ Q := by unfold Q; fun_prop
  have hHor := gs_axis_squared_horizontal_deriv Q hQ (x 2)
  have hP (i : Fin 3) : partialDeriv3 (fun y => Q (gsSquaredCoords y)) x i = 0 := by
    fin_cases i
    · have he : (fun t => Q (gsSquaredCoords (Function.update x 0 t))) =
          fun t => Q (t ^ 2, x 2) := by
        funext t
        rw [(gs_coords_update_axis x hx hy t).1]
      change deriv (fun t => Q (gsSquaredCoords (Function.update x 0 t))) (x 0) = 0
      rw [hx, he, hHor.deriv]
    · have he : (fun t => Q (gsSquaredCoords (Function.update x 1 t))) =
          fun t => Q (t ^ 2, x 2) := by
        funext t
        rw [(gs_coords_update_axis x hx hy t).2.1]
      change deriv (fun t => Q (gsSquaredCoords (Function.update x 1 t))) (x 1) = 0
      rw [hy, he, hHor.deriv]
    · unfold partialDeriv3
      have he : (fun t => Q (gsSquaredCoords (Function.update x 2 t))) = fun _ => p ψ₀ := by
        funext t
        rw [(gs_coords_update_axis x hx hy t).2.2]
        simp [Q]
      simp [he]
  intro i
  change crossProduct (μ⁻¹ • partialCurl3 (gsAxisRegularField ψ₀ u g) x)
    (gsAxisRegularField ψ₀ u g x) i = partialDeriv3 (fun y => Q (gsSquaredCoords y)) x i
  rw [hP, hB, hCurl]
  fin_cases i <;> simp [crossProduct]

end Coelestis.Plasma
