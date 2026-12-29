import Coelestis.Astrophysics.BondiMonatomicDerivativeLimit
import Coelestis.Astrophysics.BondiMonatomicGlobalLimit
import Coelestis.Astrophysics.BondiMonatomicInnerAsymptoticsAssembly

/-!
# AC-50 · Weighted convergence of critical Bondi radial derivatives

For steady spherical Newtonian flow near the monatomic endpoint, the selected
critical profiles have bounded logarithmic slopes through the moving sonic
radius. Normalize each Bernoulli factor as a binary relative entropy to bound
the Mach slope, then use the reconstructed density and mass conservation to
bound the physical field slopes. The inner coefficients, compact derivative
limit and common far-field bounds give weighted convergence on all positive radii.

Catalogue id AC-50. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

private noncomputable def binaryDivergence (k q : ℝ) : ℝ :=
  k * Real.log (k / q) + (1 - k) * Real.log ((1 - k) / (1 - q))

private theorem binaryDivergence_upper {k q : ℝ}
    (hk : 0 < k) (hk' : k < 1) (hq : 0 < q) (hq' : q < 1) :
    binaryDivergence k q ≤ (q - k)^2 / (q * (1 - q)) := by
  have hq'' := sub_pos.mpr hq'
  calc
    _ ≤ k * (k / q - 1) + (1 - k) * ((1 - k) / (1 - q) - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hk hq)) hk.le)
        (mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hk') hq'')) (sub_nonneg.mpr hk'.le))
    _ = _ := by field_simp [hq.ne', hq''.ne']; ring

private theorem log_ratio_lower {k q : ℝ} (hk : 0 < k) (hq : 0 < q) :
    2 * (k - Real.sqrt k * Real.sqrt q) ≤ k * Real.log (k / q) := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (div_pos hq hk))
  rw [Real.sqrt_eq_rpow, Real.log_rpow (div_pos hq hk),
    Real.log_div hq.ne' hk.ne', ← Real.sqrt_eq_rpow] at h
  rw [Real.sqrt_div hq.le] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * k by positivity)
  rw [Real.log_div hk.ne' hq.ne']
  have hs := Real.sq_sqrt hk.le
  have he : k * (Real.sqrt q / Real.sqrt k) = Real.sqrt k * Real.sqrt q := by
    calc
      _ = (Real.sqrt k)^2 * (Real.sqrt q / Real.sqrt k) := by rw [hs]
      _ = _ := by field_simp [(Real.sqrt_pos.2 hk).ne']
  have hh : 2 * k * (Real.sqrt q / Real.sqrt k - 1) =
      2 * (Real.sqrt k * Real.sqrt q - k) := by linear_combination 2 * he
  rw [hh] at hm
  linarith

private theorem binaryDivergence_lower {k q : ℝ}
    (hk : 0 < k) (hk' : k < 1) (hq : 0 < q) (hq' : q < 1) :
    (q - k)^2 ≤ 4 * binaryDivergence k q := by
  have hs := Real.sq_sqrt hk.le
  have ht := Real.sq_sqrt hq.le
  have hs' := Real.sq_sqrt (sub_nonneg.mpr hk'.le)
  have ht' := Real.sq_sqrt (sub_nonneg.mpr hq'.le)
  have hd₁ := log_ratio_lower hk hq
  have hd₂ := log_ratio_lower (sub_pos.mpr hk') (sub_pos.mpr hq')
  have hSum : (Real.sqrt q - Real.sqrt k)^2 ≤ binaryDivergence k q := by
    unfold binaryDivergence
    nlinarith only [hs, ht, hs', ht', hd₁, hd₂,
      sq_nonneg (Real.sqrt (1 - q) - Real.sqrt (1 - k))]
  have hBound : (Real.sqrt q + Real.sqrt k)^2 ≤ 4 := by
    have hsOne := (Real.sqrt_le_one).2 hk'.le
    have htOne := (Real.sqrt_le_one).2 hq'.le
    calc
      _ ≤ (2 : ℝ)^2 := (sq_le_sq₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (show (0 : ℝ) ≤ 2 by norm_num)).2 (by linarith)
      _ = _ := by norm_num
  calc
    _ = (Real.sqrt q - Real.sqrt k)^2 * (Real.sqrt q + Real.sqrt k)^2 := by
      rw [← mul_pow, show (Real.sqrt q - Real.sqrt k) * (Real.sqrt q + Real.sqrt k) =
        (Real.sqrt q)^2 - (Real.sqrt k)^2 by ring, ht, hs]
    _ ≤ (Real.sqrt q - Real.sqrt k)^2 * 4 :=
      mul_le_mul_of_nonneg_left hBound (sq_nonneg _)
    _ ≤ _ := by linarith

private noncomputable def tilted (k w : ℝ) : ℝ := k * w / (1 - k + k * w)

private theorem tilted_spec {k w : ℝ} (hk : 0 < k) (hk' : k < 1) (hw : 0 < w) :
    0 < tilted k w ∧ tilted k w < 1 ∧
      1 - tilted k w = (1 - k) / (1 - k + k * w) := by
  have hden : 0 < 1 - k + k * w := add_pos (sub_pos.mpr hk') (mul_pos hk hw)
  refine ⟨div_pos (mul_pos hk hw) hden, (div_lt_one hden).2 ?_, ?_⟩
  · linarith
  · unfold tilted
    field_simp [hden.ne']
    ring

private theorem twoPowers_normal_form {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) :
    bondiTwoPowers a b u = (1 - b / (a + b) + b / (a + b) * u ^ (a + b)) / u ^ b := by
  have hab := (add_pos ha hb).ne'
  have hs : u ^ (a + b) / u ^ b = u ^ a := by
    rw [Real.rpow_add hu, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hu _).ne']
  rw [bondiTwoPowers, add_div, mul_div_assoc, hs, Real.rpow_neg hu.le]
  have he : a / (a + b) = 1 - b / (a + b) := by
    field_simp [hab]
    ring
  rw [he]
  simp only [div_eq_mul_inv]
  ring

private theorem twoPowers_log_eq_divergence {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) :
    Real.log (bondiTwoPowers a b u) =
      binaryDivergence (b / (a + b)) (tilted (b / (a + b)) (u ^ (a + b))) := by
  let k := b / (a + b)
  let w := u ^ (a + b)
  let A := 1 - k + k * w
  have hk : 0 < k := div_pos hb (add_pos ha hb)
  have hk' : k < 1 := (div_lt_one (add_pos ha hb)).2 (by linarith)
  have hw : 0 < w := Real.rpow_pos_of_pos hu _
  have hA : 0 < A := add_pos (sub_pos.mpr hk') (mul_pos hk hw)
  have hka : k / tilted k w = A / w := by
    unfold tilted
    field_simp [hA.ne', hk.ne', hw.ne']
    ring
  have hkb : (1 - k) / (1 - tilted k w) = A := by
    rw [(tilted_spec hk hk' hw).2.2]
    field_simp [hA.ne', (sub_pos.mpr hk').ne']
    rfl
  rw [twoPowers_normal_form ha hb hu]
  change Real.log (A / u ^ b) = k * Real.log (k / tilted k w) +
    (1 - k) * Real.log ((1 - k) / (1 - tilted k w))
  rw [hka, hkb, Real.log_div hA.ne' (Real.rpow_pos_of_pos hu _).ne',
    Real.log_div hA.ne' hw.ne', Real.log_rpow hu, show Real.log w = (a + b) * Real.log u from
      Real.log_rpow hu _]
  have hbEq : k * (a + b) = b := div_mul_cancel₀ _ (add_pos ha hb).ne'
  linear_combination Real.log u * hbEq

private theorem twoPowers_log_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} {u' x : ℝ} (hu : 0 < u x) (hdu : HasDerivAt u u' x) :
    HasDerivAt (fun t => Real.log (bondiTwoPowers a b (u t)))
      ((a + b) * (tilted (b / (a + b)) ((u x) ^ (a + b)) - b / (a + b)) *
        (u' / u x)) x := by
  let k := b / (a + b)
  let A := fun t => 1 - k + k * (u t) ^ (a + b)
  have hab : 0 < a + b := add_pos ha hb
  have hk : 0 < k := div_pos hb hab
  have hk' : k < 1 := (div_lt_one hab).2 (by linarith)
  have hA : 0 < A x := add_pos (sub_pos.mpr hk') (mul_pos hk (Real.rpow_pos_of_pos hu _))
  have hPow (y : ℝ) := hdu.rpow_const (p := y) (Or.inl hu.ne')
  have hDerA := ((hPow (a + b)).const_mul k).const_add (1 - k)
  refine (((hDerA.log hA.ne').sub ((hPow b).log (Real.rpow_pos_of_pos hu _).ne')).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · change k * (u' * (a + b) * u x ^ (a + b - 1)) / A x -
      u' * b * u x ^ (b - 1) / u x ^ b = _
    rw [Real.rpow_sub hu, Real.rpow_sub hu, Real.rpow_one]
    change _ = (a + b) * (k * u x ^ (a + b) / A x - k) * (u' / u x)
    have hbEq : k * (a + b) = b := div_mul_cancel₀ _ hab.ne'
    have hCoef : (u' / u x) * b = (u' / u x) * (a + b) * k := by
      rw [mul_assoc, mul_comm (a + b) k, hbEq]
    calc
      _ = (u' / u x) * (a + b) * (k * u x ^ (a + b) / A x) - (u' / u x) * b := by
        field_simp [hA.ne', hu.ne', (Real.rpow_pos_of_pos hu b).ne']
      _ = _ := by rw [hCoef]; ring
  · filter_upwards [hdu.continuousAt.eventually (Ioi_mem_nhds hu)] with t ht
    change _ = Real.log (A t) - Real.log (u t ^ b)
    have hAt : 0 < A t := add_pos (sub_pos.mpr hk') (mul_pos hk (Real.rpow_pos_of_pos ht _))
    rw [twoPowers_normal_form ha hb ht, Real.log_div hAt.ne' (Real.rpow_pos_of_pos ht _).ne']

/-- The normalized critical Mach profile has a bounded logarithmic
radial slope, uniformly in the exponent and over all positive radii. -/
theorem bondi_polytropic_mach_logSlope_bound (γ : ℝ) (hγ : 3 / 2 ≤ γ) (hTop : γ < 5 / 3)
    (m : ℝ → ℝ) (hm : ∀ x > 0, IsBondiPolytropicProfileAt γ x (m x))
    (x : ℝ) (hx : 0 < x) :
    |x * deriv m x / m x| ≤ 5 := by
  have hγ₁ : 1 < γ := by linarith
  let b := bondiPolytropicExponent γ
  have hb : (2 / 5 : ℝ) ≤ b := (le_div_iff₀ (by linarith : 0 < γ + 1)).2 (by linarith)
  have hb' : b < 1 / 2 := (div_lt_iff₀ (by linarith : 0 < γ + 1)).2 (by linarith)
  have hmPos := (hm x hx).1
  by_cases hxOne : x = 1
  · subst x
    have hmOne := (hm 1 one_pos).2.2.2.2 rfl
    rw [hmOne, mul_div_assoc, div_one, one_mul,
      (bondi_polytropic_sonic_derivative γ hγ₁ hTop m (fun y hy => hm y hy)).deriv,
      abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  have hMachDer := (bondi_polytropic_mach_differentiable γ hγ₁ hTop m hm x hx).hasDerivAt
  have haM : 0 < 2 - b := by linarith
  have hbM : 0 < b := by linarith
  have haX : 0 < 2 * b := by positivity
  have hbX : 0 < 1 - 2 * b := by linarith
  have hSumM : 2 - b + b = 2 := by ring
  have hSumX : 2 * b + (1 - 2 * b) = 1 := by ring
  let k := b / 2
  let j := 1 - 2 * b
  let q := tilted k (m x ^ (2 : ℝ))
  let w := tilted j x
  have hk : 0 < k := by dsimp [k]; positivity
  have hk' : k < 1 := by dsimp [k]; linarith
  have hj : 0 < j := hbX
  have hj' : j < 1 := by dsimp [j]; linarith
  obtain ⟨hq, hq', _⟩ : 0 < q ∧ q < 1 ∧ _ :=
    tilted_spec hk hk' (Real.rpow_pos_of_pos hmPos 2)
  obtain ⟨hw, hw', _⟩ : 0 < w ∧ w < 1 ∧ _ := tilted_spec hj hj' hx
  have hIdentity (y : ℝ) (hy : 0 < y) :
      bondiTwoPowers (2 - b) b (m y) = bondiTwoPowers (2 * b) (1 - 2 * b) y := (hm y hy).2.1
  have hEq := congrArg Real.log (hIdentity x hx)
  rw [twoPowers_log_eq_divergence haM hbM hmPos, twoPowers_log_eq_divergence haX hbX hx,
    hSumM, hSumX, div_one, Real.rpow_one] at hEq
  change binaryDivergence k q = binaryDivergence j w at hEq
  have hClose : |w - j| ≤ 10 * |q - k| := by
    by_cases hQ : |q - k| ≤ 1 / 10
    · have hNear := abs_le.1 hQ
      have hLo : 1 / 10 ≤ q := by
        have hlo := hNear.1
        dsimp [k] at hlo
        linarith
      have hHi : 1 / 2 ≤ 1 - q := by
        have hhi := hNear.2
        dsimp [k] at hhi
        linarith
      have hProd : 1 / 20 ≤ q * (1 - q) := by
        simpa only [show (1 / 10 : ℝ) * (1 / 2) = 1 / 20 by norm_num] using
          mul_le_mul hLo hHi (by norm_num : 0 ≤ (1 / 2 : ℝ)) hq.le
      have hLoD := binaryDivergence_lower hj hj' hw hw'
      have hHiD := binaryDivergence_upper hk hk' hq hq'
      rw [← hEq] at hLoD
      have hRatio : (q - k)^2 / (q * (1 - q)) ≤ 20 * (q - k)^2 := by
        apply (div_le_iff₀ (mul_pos hq (sub_pos.mpr hq'))).2
        have hh := mul_le_mul_of_nonneg_right hProd (sq_nonneg (q - k))
        linarith only [hh]
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
      rw [mul_pow, sq_abs, sq_abs]
      nlinarith only [hLoD, hHiD, hRatio, sq_nonneg (q - k)]
    · have hRadAbs : |w - j| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      exact hRadAbs.trans (by linarith [lt_of_not_ge hQ])
  have hLeft := twoPowers_log_deriv haM hbM hmPos hMachDer
  have hRight := twoPowers_log_deriv haX hbX hx (hasDerivAt_id' x)
  rw [hSumM] at hLeft
  rw [hSumX, div_one, Real.rpow_one, one_mul] at hRight
  have hDerEq := (hLeft.congr_of_eventuallyEq (Filter.Eventually.mono
    (Ioi_mem_nhds hx) fun y hy => congrArg Real.log (hIdentity y hy).symm)).unique hRight
  change 2 * (q - k) * (deriv m x / m x) = (w - j) * (1 / x) at hDerEq
  have hScaled : 2 * (q - k) * (x * deriv m x / m x) = w - j := by
    calc
      _ = x * (2 * (q - k) * (deriv m x / m x)) := by ring
      _ = _ := by rw [hDerEq]; field_simp [hx.ne']
  have hmOne : m x ≠ 1 := by
    rcases lt_or_gt_of_ne hxOne with h | h
    · exact ((hm x hx).2.2.1 h).ne'
    · exact ((hm x hx).2.2.2.1 h).ne
  have hQneq : q - k ≠ 0 := by
    intro hzero
    have he : q = k := sub_eq_zero.mp hzero
    have hDen : 0 < 1 - k + k * m x ^ (2 : ℝ) :=
      add_pos (sub_pos.mpr hk') (mul_pos hk (Real.rpow_pos_of_pos hmPos _))
    change k * m x ^ (2 : ℝ) / (1 - k + k * m x ^ (2 : ℝ)) = k at he
    have he' := (div_eq_iff hDen.ne').1 he
    have hProduct : k * (1 - k) * (m x ^ (2 : ℝ) - 1) = 0 := by linear_combination he'
    have hh := (mul_eq_zero.mp hProduct).resolve_left (mul_pos hk (sub_pos.mpr hk')).ne'
    have hSquare : m x ^ (2 : ℕ) = 1 := by
      simpa only [sub_eq_zero, Real.rpow_ofNat] using hh
    exact hmOne ((sq_eq_sq₀ hmPos.le zero_le_one).1 (by simpa only [one_pow] using hSquare))
  rw [← hScaled, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at hClose
  have hP := abs_pos.2 hQneq
  exact (le_of_mul_le_mul_left (by linarith only [hClose] :
    |q - k| * |x * deriv m x / m x| ≤ |q - k| * 5) hP)

/-- The physical logarithmic slopes of density and inward speed are
uniformly bounded on the critical branches near the monatomic endpoint. -/
theorem bondi_polytropic_critical_field_deriv_bound (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ : 3 / 2 ≤ γ) (hTop : γ < 5 / 3) (ρ v : ℝ → ℝ)
    (hFlow : IsBondiPolytropicCriticalFlow p γ ρ v) (r : ℝ) (hr : 0 < r) :
    |r * deriv ρ r| ≤ 10 * ρ r ∧ |r * deriv v r| ≤ 10 * v r := by
  have hOne : 1 < γ := by linarith
  let b : ℝ := 2 / (5 - 3 * γ)
  let rs := p.G * p.M / (2 * (b * p.c ^ 2))
  let ρs := p.ρinf * b ^ (1 / (γ - 1))
  let e := 2 / (γ + 1)
  have hb : 0 < b := div_pos (by norm_num) (by linarith)
  have hrs : 0 < rs := div_pos (mul_pos p.hG p.hM)
    (mul_pos (by norm_num) (mul_pos hb (pow_pos p.hc 2)))
  have he : 0 < e := div_pos (by norm_num) (by linarith)
  have he' : e ≤ 1 := (div_le_one (by linarith : 0 < γ + 1)).2 (by linarith)
  obtain ⟨m, hm, _⟩ := bondi_polytropic_transonic_profile γ hOne hTop
  let x := fun s => s / rs
  let W := fun s => m (x s) * x s ^ 2
  have hx (s : ℝ) (hs : 0 < s) : 0 < x s := div_pos hs hrs
  have hmPos := (hm (x r) (hx r hr)).1
  have hW : 0 < W r := mul_pos hmPos (sq_pos_of_pos (hx r hr))
  have hRhoEq (s : ℝ) (hs : 0 < s) : ρs * (W s) ^ (-e) = ρ s := by
    obtain ⟨z, hz, hρ, _⟩ :=
      bondi_polytropic_critical_mach_reconstruction p γ hOne hTop ρ v hFlow s hs
    have hEz := (bondi_polytropic_mach_unique γ (x s) hOne hTop (hx s hs)).unique
      hz (hm (x s) (hx s hs))
    change ρ s = ρs * (z * x s ^ 2) ^ (-e) at hρ
    rw [hEz] at hρ
    exact hρ.symm
  let L := x r * deriv m (x r) / m (x r)
  have hL : |L| ≤ 5 := bondi_polytropic_mach_logSlope_bound γ hγ hTop m hm (x r) (hx r hr)
  have hXd : HasDerivAt x (1 / rs) r := (hasDerivAt_id' r).div_const _
  have hMd := (bondi_polytropic_mach_differentiable γ hOne hTop m hm (x r)
    (hx r hr)).hasDerivAt.comp r hXd
  have hWd : HasDerivAt W (W r * ((2 + L) / r)) r := by
    apply (hMd.fun_mul (hXd.pow 2)).congr_deriv
    have hmScaled : m (r * rs⁻¹) ≠ 0 := by
      simpa only [x, div_eq_mul_inv] using hmPos.ne'
    dsimp [W, x, L]
    simp only [div_eq_mul_inv]
    field_simp [hrs.ne', hr.ne', hmScaled]
    simp only [div_eq_mul_inv]
    linear_combination (-(r * deriv m (r * rs⁻¹))) * (mul_inv_cancel₀ hmScaled)
  have hD : HasDerivAt ρ (ρ r * (-e * (2 + L)) / r) r := by
    refine (((hWd.rpow_const (p := -e) (Or.inl hW.ne')).const_mul ρs).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hr) fun s hs => (hRhoEq s hs).symm)
    change ρs * (W r * ((2 + L) / r) * (-e) * W r ^ (-e - 1)) = _
    rw [Real.rpow_sub hW, Real.rpow_one, ← hRhoEq r hr]
    field_simp [hW.ne', hr.ne']
  let C : ℝ := 4 * Real.pi * (b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b) *
    p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3
  have hFlux (s : ℝ) (hs : 0 < s) : 4 * Real.pi * s ^ 2 * ρ s * v s = C :=
    hFlow.2.1 s hs
  have hρ := (hFlow.1 r hr).1
  have hv := (hFlow.1 r hr).2
  have hDen : 4 * Real.pi * r ^ 2 * ρ r ≠ 0 := by positivity
  have hVle (s : ℝ) (hs : 0 < s) : C / (4 * Real.pi * s ^ 2 * ρ s) = v s := by
    apply (div_eq_iff (by positivity [Real.pi_pos, (hFlow.1 s hs).1])).2
    rw [← hFlux s hs]
    ring
  have hVd := (hasDerivAt_const r C).fun_div
    ((((hasDerivAt_id' r).pow 2).const_mul (4 * Real.pi)).fun_mul hD) hDen
  have hV := (hVd.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hr) fun s hs => (hVle s hs).symm)).deriv
  have hVIdentity : r * deriv v r = v r * (-2 - (-e * (2 + L))) := by
    rw [hV, ← hFlux r hr]
    simp only [Pi.pow_apply]
    field_simp [hr.ne', hρ.ne', Real.pi_ne_zero]
    ring
  have hDensitySlope : |-e * (2 + L)| ≤ 7 := by
    rw [abs_mul, abs_neg, abs_of_pos he]
    have hTriangle : |2 + L| ≤ 7 := (abs_add_le (2 : ℝ) L).trans
      (by rw [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]; linarith)
    exact (mul_le_of_le_one_left (abs_nonneg _) he').trans hTriangle
  constructor
  · rw [hD.deriv, show r * (ρ r * (-e * (2 + L)) / r) = ρ r * (-e * (2 + L)) from
      by field_simp [hr.ne'] <;> ring, abs_mul, abs_of_pos hρ]
    exact (mul_le_mul_of_nonneg_left hDensitySlope hρ.le).trans (by linarith)
  · rw [hVIdentity, abs_mul, abs_of_pos hv]
    have hTriangle : |-2 - (-e * (2 + L))| ≤ 2 + |-e * (2 + L)| := by
      simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        using abs_sub_le (-2 : ℝ) 0 (-e * (2 + L))
    have hVelSlope : |-2 - (-e * (2 + L))| ≤ 9 := hTriangle.trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hVelSlope hv.le).trans (by linarith)

/-- Critical Bondi density and speed derivatives converge uniformly over all
positive radii with truncated powers strictly above 5/2 and 3/2 respectively. -/
theorem bondi_radial_derivatives_uniform_weighted_limit (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (s t : ℝ) (hs : 5 / 2 < s) (ht : 3 / 2 < t) :
    TendstoUniformlyOn
      (fun γ r => ((min r 1) ^ s * deriv (ρ γ) r, (min r 1) ^ t * deriv (v γ) r))
      (fun r => ((min r 1) ^ s * deriv ρ₀ r, (min r 1) ^ t * deriv v₀ r))
      (𝓝[<] (5 / 3 : ℝ)) (Ioi 0) := by
  let l := 𝓝[<] (5 / 3 : ℝ)
  have hParam : ∀ᶠ γ in l, 3 / 2 ≤ γ ∧ γ < 5 / 3 := by
    have hLeft : ∀ᶠ γ in l, γ ∈ Ici (3 / 2 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by norm_num))
    exact hLeft.and self_mem_nhdsWithin
  have hPrelim (r : ℝ) (hr : 0 < r) :
      ∀ᶠ γ in l, |r * deriv (ρ γ) r| ≤ 10 * ρ γ r ∧ |r * deriv (v γ) r| ≤ 10 * v γ r :=
    hParam.mono fun γ hγ =>
      bondi_polytropic_critical_field_deriv_bound p γ hγ.1 hγ.2 (ρ γ) (v γ)
        (hFamily γ (by linarith [hγ.1]) hγ.2) r hr
  have hEndBound (r : ℝ) (hr : 0 < r) :
      |r * deriv ρ₀ r| ≤ 10 * ρ₀ r ∧ |r * deriv v₀ r| ≤ 10 * v₀ r := by
    have hAt : r ∈ Icc r r := ⟨le_rfl, le_rfl⟩
    have hField := (bondi_physical_fields_uniformly_tendsto_monatomic
      p ρ v ρ₀ v₀ hFamily hEndpoint r r hr).tendsto_at hAt
    have hDer := (bondi_radial_derivatives_uniformly_tendsto_monatomic
      p ρ v ρ₀ v₀ hFamily hEndpoint r r hr).tendsto_at hAt
    exact ⟨le_of_tendsto_of_tendsto (hDer.fst_nhds.const_mul r).abs (hField.fst_nhds.const_mul 10)
        ((hPrelim r hr).mono fun _ h => h.1),
      le_of_tendsto_of_tendsto (hDer.snd_nhds.const_mul r).abs (hField.snd_nhds.const_mul 10)
        ((hPrelim r hr).mono fun _ h => h.2)⟩
  have hExterior (a : ℝ) (ha : 0 < a) :
      TendstoUniformlyOn (fun γ r => (deriv (ρ γ) r, deriv (v γ) r))
        (fun r => (deriv ρ₀ r, deriv v₀ r)) l (Ici a) := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    obtain ⟨R, _, hEndFar, hNearFar⟩ :=
      bondi_physical_fields_uniform_far_field p ρ v ρ₀ v₀ hFamily hEndpoint 1 one_pos
    let C := p.ρinf + 1
    let B := max R (max a (20 * C / ε))
    have hCompact := Metric.tendstoUniformlyOn_iff.1
      (bondi_radial_derivatives_uniformly_tendsto_monatomic p ρ v ρ₀ v₀ hFamily hEndpoint a B ha) ε hε
    have hFarBound (d u : ℝ) (h : dist (d, u) (p.ρinf, 0) < 1) : d < C ∧ u < C := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at h
      exact ⟨by dsimp [C]; linarith [(abs_lt.mp h.1).2],
        by dsimp [C]; linarith [(abs_lt.mp h.2).2, p.hρinf]⟩
    filter_upwards [hCompact, hNearFar, hParam] with γ hCompact hNearFar hγ
    intro r hr
    by_cases hCompactR : r ≤ B
    · exact hCompact r ⟨hr, hCompactR⟩
    · have hrPos : 0 < r := ha.trans_le hr
      have hFarR : R ≤ r := (le_max_left _ _).trans (le_of_not_ge hCompactR)
      have hLarge : 20 * C / ε ≤ r :=
        ((le_max_right a _).trans (le_max_right R _)).trans (le_of_not_ge hCompactR)
      have hThreshold : 10 * C ≤ r * (ε / 2) := by
        calc
          10 * C = (20 * C) / 2 := by ring
          _ ≤ (r * ε) / 2 := div_le_div_of_nonneg_right ((div_le_iff₀ hε).1 hLarge) (by norm_num)
          _ = _ := by ring
      have hSmallDeriv (u d : ℝ) (hu : u < C) (hd : |r * d| ≤ 10 * u) :
          |d| < ε / 2 := by
        apply (mul_lt_mul_iff_right₀ hrPos).1
        calc
          _ = |r * d| := by rw [abs_mul, abs_of_pos hrPos]
          _ ≤ 10 * u := hd
          _ < 10 * C := mul_lt_mul_of_pos_left hu (by norm_num)
          _ ≤ _ := hThreshold
      obtain ⟨hd₀, hu₀⟩ := hFarBound _ _ (hEndFar r hFarR)
      obtain ⟨hd, hu⟩ := hFarBound _ _ (hNearFar r hFarR)
      have hD₀ := hEndBound r hrPos
      have hD := bondi_polytropic_critical_field_deriv_bound p γ hγ.1 hγ.2 (ρ γ) (v γ)
        (hFamily γ (by linarith [hγ.1]) hγ.2) r hrPos
      have hTriangle (z w : ℝ) (hz : |z| < ε / 2) (hw : |w| < ε / 2) :
          dist z w < ε := by
        rw [Real.dist_eq]
        have h := abs_sub_le z 0 w
        rw [sub_zero, zero_sub, abs_neg] at h
        linarith
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hTriangle _ _ (hSmallDeriv _ _ hd₀ hD₀.1) (hSmallDeriv _ _ hd hD.1),
        hTriangle _ _ (hSmallDeriv _ _ hu₀ hD₀.2) (hSmallDeriv _ _ hu hD.2)⟩
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  have hRpow (q : ℝ) (hq : 0 < q) :
      Tendsto (fun r : ℝ => r ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hq.ne'] using
      ((Real.continuousAt_rpow_const (0 : ℝ) q (Or.inr hq.le)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  obtain ⟨hEndD, hEndV⟩ := bondi_monatomic_critical_inner_asymptotics p ρ₀ v₀ hEndpoint
  have hEndD' : Tendsto (fun r => r ^ (s - 1) * ρ₀ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hRaw := (hRpow (s - 5 / 2) (by linarith)).mul hEndD
    rw [zero_mul] at hRaw
    apply hRaw.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
    change 0 < r at hr
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (r ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hr.le,
      ← mul_assoc, ← Real.rpow_add hr]
    congr 2
    push_cast
    ring
  have hEndV' : Tendsto (fun r => r ^ (t - 1) * v₀ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hRaw := (hRpow (t - 3 / 2) (by linarith)).mul hEndV
    rw [zero_mul] at hRaw
    apply hRaw.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
    change 0 < r at hr
    rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hr, show t - 3 / 2 + 1 / 2 = t - 1 by ring]
  have hEndSmall : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r ^ (s - 1) * ρ₀ r < ε / 40 ∧ r ^ (t - 1) * v₀ r < ε / 40 :=
    (hEndD'.eventually (Iio_mem_nhds (by positivity))).and
      (hEndV'.eventually (Iio_mem_nhds (by positivity)))
  obtain ⟨a, ha, hEndSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hEndSmall
  let a' := min a 1
  have ha' : 0 < a' := lt_min ha zero_lt_one
  have hFar := Metric.tendstoUniformlyOn_iff.1
    (hExterior a' ha') ε hε
  have hWeighted := Metric.tendstoUniformlyOn_iff.1
    (bondi_physical_fields_uniform_weighted_limit p ρ v ρ₀ v₀ hFamily hEndpoint
      (s - 1) (t - 1) (by linarith) (by linarith)) (ε / 40) (by positivity)
  filter_upwards [hParam, hFar, hWeighted] with γ hγ hFar hWeighted
  intro r hr
  change 0 < r at hr
  by_cases hAway : a' ≤ r
  · have hClose := hFar r hAway
    rw [Prod.dist_eq, max_lt_iff] at hClose ⊢
    have hWeight (q : ℝ) (hq : 0 ≤ q) (u w : ℝ) :
        dist ((min r 1) ^ q * u) ((min r 1) ^ q * w) ≤ dist u w := by
      have hBase : 0 ≤ min r 1 := le_min hr.le zero_le_one
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hBase _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one hBase (min_le_right _ _) hq)
    exact ⟨(hWeight s (by linarith) _ _).trans_lt hClose.1,
      (hWeight t (by linarith) _ _).trans_lt hClose.2⟩
  · have hr' := lt_of_not_ge hAway
    have hr1 := hr'.le.trans (min_le_right a 1)
    obtain ⟨hD₀, hV₀⟩ := hEndSmall ⟨hr, hr'.trans_le (min_le_left a 1)⟩
    have hClose := hWeighted r hr
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, min_eq_left hr1] at hClose
    have hD := bondi_polytropic_critical_field_deriv_bound p γ hγ.1 hγ.2 (ρ γ) (v γ)
      (hFamily γ (by linarith [hγ.1]) hγ.2) r hr
    have hDend := hEndBound r hr
    have hCombine (q u u₀ d d₀ : ℝ)
        (h₀ : r ^ (q - 1) * u₀ < ε / 40)
        (h : |r ^ (q - 1) * u₀ - r ^ (q - 1) * u| < ε / 40)
        (hDer : |r * d| ≤ 10 * u) (hDer₀ : |r * d₀| ≤ 10 * u₀) :
        dist (r ^ q * d₀) (r ^ q * d) < ε := by
      have hWeight (z : ℝ) : |r ^ q * z| = r ^ (q - 1) * |r * z| := by
        rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg (Real.rpow_nonneg hr.le _),
          Real.rpow_sub hr, Real.rpow_one]
        field_simp [hr.ne']
      rw [Real.dist_eq]
      have hTriangle : |r ^ q * d₀ - r ^ q * d| ≤ |r ^ q * d₀| + |r ^ q * d| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (r ^ q * d₀) 0 (r ^ q * d)
      refine hTriangle.trans_lt ?_
      rw [hWeight, hWeight]
      have hB : r ^ (q - 1) * |r * d| ≤ 10 * (r ^ (q - 1) * u) :=
        (mul_le_mul_of_nonneg_left hDer (Real.rpow_nonneg hr.le (q - 1))).trans_eq (by ring)
      have hB₀ : r ^ (q - 1) * |r * d₀| ≤ 10 * (r ^ (q - 1) * u₀) :=
        (mul_le_mul_of_nonneg_left hDer₀ (Real.rpow_nonneg hr.le (q - 1))).trans_eq (by ring)
      have hClose' := (abs_lt.mp h).1
      linarith only [hε, h₀, hB, hB₀, hClose']
    rw [Prod.dist_eq, max_lt_iff, min_eq_left hr1]
    exact ⟨hCombine s _ _ _ _ hD₀ hClose.1 hD.1 hDend.1,
      hCombine t _ _ _ _ hV₀ hClose.2 hD.2 hDend.2⟩

end Coelestis.Astrophysics
