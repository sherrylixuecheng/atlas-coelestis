import Coelestis.ClassicalMechanics.BertrandOrbitClosure

/-!
# CM-11 · Bertrand: the linearized closure from closure of the true orbits at every radius

**Theory.** Bertrand's theorem (1873): if every bounded orbit near every circular orbit of an
attractive central force closes, the force is `k / r²` or `k r`. CM-11.17 still took round 1's
`hclose` (the linearized apsidal angle `π / √(3 + r F'/F)` is a rational multiple of `π` at every
radius). Here it is derived from closure of the true orbits about each circular orbit.

**Setting.** `F > 0` and `C⁴` on `(0, ∞)`, every circular orbit stable (`3 + r F'(r)/F(r) > 0`).
About the circular orbit of radius `r₀` the Binet equation, normalized by `u = v / r₀`, reads
`v'' + v = J_{r₀}(v)` with `J_{r₀}(v) = F(r₀ / v) / (F(r₀) v²)`, so `J_{r₀}(1) = 1` and
`1 - J_{r₀}'(1) = 3 + r₀ F'(r₀)/F(r₀)`. "Every bounded orbit near each circular orbit closes"
means: for each `r₀ > 0` there is `ρ > 0` such that every solution with `|v - 1| < ρ` is periodic
in the orbital angle with period `2π m`, `m` a positive integer (the form of CM-11.15).

1. `linear_closure_of_orbit_closure`: for `J` `C⁴` near `1` with `J(1) = 1`, `J'(1) = 1 - β²`,
   closure of the orbits near `u = 1` makes the period `T(a)` of the amplitude-`a` orbit constant,
   and its limit `2π/β` then gives `π / β ∈ ℚ π`.
2. `binet_closure_at_radius`: the normalized `J_{r₀}` satisfies these hypotheses with
   `β = √(3 + r₀ F'(r₀)/F(r₀))`, so `hclose` holds at `r₀`.
3. `bertrand_of_all_orbit_closure`: Bertrand's classification with no linearized or
   amplitude-expansion input: rounds 1 (CM-11.6) and 3 (CM-11.17) applied to the derived `hclose`.
4. `kepler_binet_orbits_closed`: every solution of `u'' + u = 1` is `2π`-periodic (non-vacuity of
   the closure hypothesis for the inverse-square law).

**Assumptions not derived here.** The reduction from Newton's equations to Binet's equation, as in
CM-11.1–CM-11.17.
-/

namespace Coelestis.ClassicalMechanics

open Filter Topology Asymptotics Set Real

/-- A continuous function on `(0, δ)` with rational values is constant. -/
private theorem rat_valued_const_Ioo {g : ℝ → ℝ} {δ : ℝ}
    (hg : ContinuousOn g (Ioo 0 δ)) (hrat : ∀ a ∈ Ioo 0 δ, ∃ q : ℚ, g a = q) {a b : ℝ}
    (ha : a ∈ Ioo 0 δ) (hb : b ∈ Ioo 0 δ) : g a = g b := by
  by_contra hne
  have key : ∀ {s t : ℝ}, s ∈ Ioo 0 δ → t ∈ Ioo 0 δ → ¬ g s < g t := by
    intro s t hs ht hst
    obtain ⟨r, hr, hsr, hrt⟩ := exists_irrational_btwn hst
    have hpre : IsPreconnected (g '' Ioo 0 δ) := isPreconnected_Ioo.image g hg
    obtain ⟨w, hw, rfl⟩ := hpre.Icc_subset ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ ⟨hsr.le, hrt.le⟩
    obtain ⟨q, hq⟩ := hrat w hw
    exact hr ⟨q, hq.symm⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key ha hb hlt
  · exact key hb ha hgt

/-- **Linearized closure from closure of the true orbits.** Let `J` be `C⁴` near `1`,
`J(1) = 1`, `J'(1) = 1 - β²`, `β > 0`. If every solution of `u'' + u = J(u)` staying within `r`
of `u = 1` is periodic with period `2π m` (`m` a positive integer), then the linearized apsidal
angle `π / β` is a rational multiple of `π`. -/
theorem linear_closure_of_orbit_closure {J : ℝ → ℝ} {β r : ℝ} (hβ0 : 0 < β)
    (hJ4 : ContDiffAt ℝ 4 J 1) (hJ1 : J 1 = 1) (hJd : HasDerivAt J (1 - β ^ 2) 1) (hr : 0 < r)
    (hclosed : ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' (J (u θ) - u θ) θ) → (∀ θ, |u θ - 1| < r) →
      ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    ∃ q : ℚ, π / β = q * π := by
  obtain ⟨ρ, hρ, h, h', h₂, h₃, h0, hh, hh'c, hpos, hM, hT⟩ :=
    morse_coordinate_exists hβ0 hJ4 hJ1 hJd
  have h0mem : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  -- amplitudes `a ∈ (0, δ)` keep the orbit within `r` of the circle
  obtain ⟨δ₁, hδ₁, hδ₁b⟩ := Metric.continuousAt_iff.1 (hh 0 h0mem).continuousAt r hr
  set δ := min δ₁ (ρ / 2) with hδ
  have hδpos : 0 < δ := lt_min hδ₁ (by linarith)
  set T : ℝ → ℝ := fun a => ∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β with hT_def
  -- rationality of `T(a) / 2π`
  have hrat : ∀ a ∈ Ioo 0 δ, ∃ q : ℚ, T a / (2 * π) = q := by
    intro a ha
    have haa : |a| = a := abs_of_pos ha.1
    have haρ : |a| < ρ := by rw [haa]; linarith [ha.2, min_le_right δ₁ (ρ / 2)]
    obtain ⟨u, u', hu, hu', hbd, hper, hmin⟩ := binet_orbit_of_morse hβ0 hh hh'c hpos hM haρ
    have hnear : ∀ θ, |u θ - 1| < r := by
      intro θ
      obtain ⟨s, hs, hus⟩ := hbd θ
      have hsd : dist s 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero]; linarith [ha.2, min_le_left δ₁ (ρ / 2)]
      have := hδ₁b hsd
      rw [Real.dist_eq, h0, sub_zero] at this
      rw [hus]; simpa using this
    obtain ⟨m, hm, hmper⟩ := hclosed u u' hu hu' hnear
    obtain ⟨n, hn⟩ := hmin ha.1.ne' _ hmper
    have hn0 : (n : ℝ) ≠ 0 := by
      rintro h; rw [h, zero_mul] at hn
      have : (0 : ℝ) < 2 * π * m := by positivity
      linarith
    refine ⟨(m : ℚ) / n, ?_⟩
    push_cast
    show (∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β) / (2 * π) = m / n
    rw [div_eq_div_iff (by positivity) hn0]
    linear_combination -hn
  -- continuity of `T` on `(0, δ)` (clamp `h'` to `[-ρ/2, ρ/2]`)
  have hTc : ContinuousOn T (Ioo 0 δ) := by
    set H : ℝ → ℝ := fun s => h' (max (-(ρ / 2)) (min (ρ / 2) s)) with hH
    have hHc : Continuous H := hh'c.comp_continuous (by fun_prop) fun s =>
      ⟨by linarith [le_max_left (-(ρ / 2)) (min (ρ / 2) s)],
        by linarith [max_le (by linarith : -(ρ / 2) ≤ ρ / 2) (min_le_left (ρ / 2) s)]⟩
    have hc : Continuous fun a => ∫ φ in (0 : ℝ)..2 * π, H (a * sin φ) / β :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun a φ => H (a * sin φ) / β)
        ((hHc.comp (continuous_fst.mul (continuous_sin.comp continuous_snd))).div_const β) _ _
    refine hc.continuousOn.congr fun a ha => ?_
    show (∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β) = ∫ φ in (0 : ℝ)..2 * π, H (a * sin φ) / β
    congr 1; funext φ
    have h1 : |a * sin φ| ≤ ρ / 2 := by
      rw [abs_mul, abs_of_pos ha.1]
      calc a * |sin φ| ≤ a * 1 := mul_le_mul_of_nonneg_left (abs_sin_le_one φ) ha.1.le
        _ ≤ ρ / 2 := by linarith [ha.2, min_le_right δ₁ (ρ / 2)]
    have h2 : max (-(ρ / 2)) (min (ρ / 2) (a * sin φ)) = a * sin φ := by
      rw [min_eq_right (le_of_abs_le h1), max_eq_right (neg_le_of_abs_le h1)]
    simp only [hH, h2]
  -- `T` is constant on `(0, δ)`
  have hhalf : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  have hconst : ∀ a ∈ Ioo 0 δ, T a = T (δ / 2) := by
    intro a ha
    have := rat_valued_const_Ioo (g := fun a => T a / (2 * π))
      (hTc.div_const _) hrat ha hhalf
    have hpi : (2 * π) ≠ 0 := by positivity
    simpa [div_left_inj₀ hpi] using this
  have hD := (period_integral_expansion hρ hh'c hT).mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  set c := β * T (δ / 2) with hc
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδpos
  have hD' : (fun a : ℝ => (c - 2 * π) - 3 * π * h₃ * a ^ 2) =o[𝓝[>] 0] fun a => a ^ 2 := by
    refine hD.congr' ?_ EventuallyEq.rfl
    filter_upwards [hev] with a ha
    have h1 : (∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ)) = β * T a := by
      show _ = β * ∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β
      rw [intervalIntegral.integral_div]; field_simp
    rw [h1, hconst a ha, hc]; ring
  have hsq : Tendsto (fun a : ℝ => a ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hc0 : c - 2 * π = 0 := by
    have t1 := hD'.trans_tendsto hsq
    have t2 : Tendsto (fun a : ℝ => (c - 2 * π) - 3 * π * h₃ * a ^ 2) (𝓝[>] 0)
        (𝓝 ((c - 2 * π) - 3 * π * h₃ * 0)) := (tendsto_const_nhds.sub (hsq.const_mul _))
    rw [mul_zero, sub_zero] at t2
    exact tendsto_nhds_unique t2 t1
  obtain ⟨q, hq⟩ := hrat (δ / 2) hhalf
  refine ⟨q, ?_⟩
  have e : T (δ / 2) * β = 2 * π := by
    have e1 : c = 2 * π := by linarith
    rw [hc] at e1; linear_combination e1
  rw [← hq, eq_div_of_mul_eq hβ0.ne' e]
  field_simp

/-- **The normalized Binet equation about the circular orbit of radius `r₀`.** For `F > 0` and
`C⁴` on `(0, ∞)`, `J_{r₀}(v) = F(r₀ / v) / (F(r₀) v²)` is `C⁴` near `1`, `J_{r₀}(1) = 1` and
`J_{r₀}'(1) = 1 - (3 + r₀ F'(r₀)/F(r₀))`. Hence, if the circular orbit is stable and every orbit
near it closes, the linearized apsidal angle `π / √(3 + r₀ F'(r₀)/F(r₀))` is a rational multiple
of `π`. -/
theorem binet_closure_at_radius {F : ℝ → ℝ} {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hF : 0 < F r₀)
    (hF4 : ContDiffOn ℝ 4 F (Ioi 0)) (hstable : 0 < 3 + r₀ * deriv F r₀ / F r₀) (hρ : 0 < ρ)
    (hclosed : ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' ((F r₀)⁻¹ * F (r₀ * (u θ)⁻¹) * ((u θ)⁻¹) ^ 2 - u θ) θ) →
      (∀ θ, |u θ - 1| < ρ) → ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    ∃ q : ℚ, π / √(3 + r₀ * deriv F r₀ / F r₀) = q * π := by
  have hFr : ContDiffAt ℝ 4 F r₀ := hF4.contDiffAt (Ioi_mem_nhds hr₀)
  have hFr' : ContDiffAt ℝ 4 F (r₀ * 1⁻¹) := by rw [inv_one, mul_one]; exact hFr
  have hinv : ContDiffAt ℝ 4 (fun v : ℝ => v⁻¹) 1 := contDiffAt_inv ℝ one_ne_zero
  have hJ4 : ContDiffAt ℝ 4 (fun v : ℝ => (F r₀)⁻¹ * F (r₀ * v⁻¹) * (v⁻¹) ^ 2) 1 :=
    (contDiffAt_const.mul (hFr'.comp 1 (contDiffAt_const.mul hinv))).mul (hinv.pow 2)
  have hJ1 : (F r₀)⁻¹ * F (r₀ * (1 : ℝ)⁻¹) * ((1 : ℝ)⁻¹) ^ 2 = 1 := by
    rw [inv_one, mul_one, one_pow, mul_one, inv_mul_cancel₀ hF.ne']
  have hd : HasDerivAt F (deriv F r₀) (r₀ * 1⁻¹) := by
    rw [inv_one, mul_one]
    exact (hFr.differentiableAt (by norm_num)).hasDerivAt
  have hi : HasDerivAt (fun v : ℝ => v⁻¹) (-((1 : ℝ) ^ 2)⁻¹) 1 := hasDerivAt_inv one_ne_zero
  have hc : HasDerivAt (fun v : ℝ => F (r₀ * v⁻¹)) (deriv F r₀ * (r₀ * -((1 : ℝ) ^ 2)⁻¹)) 1 :=
    HasDerivAt.comp (h := fun v : ℝ => r₀ * v⁻¹) 1 hd (hi.const_mul r₀)
  have hJd : HasDerivAt (fun v : ℝ => (F r₀)⁻¹ * F (r₀ * v⁻¹) * (v⁻¹) ^ 2)
      (1 - √(3 + r₀ * deriv F r₀ / F r₀) ^ 2) 1 := by
    refine ((hc.const_mul (F r₀)⁻¹).mul (hi.pow 2)).congr_deriv ?_
    rw [Real.sq_sqrt hstable.le]
    simp only [Pi.pow_apply, inv_one, mul_one, one_pow]
    field_simp
    ring
  exact linear_closure_of_orbit_closure (Real.sqrt_pos.2 hstable) hJ4 hJ1 hJd hρ hclosed

/-- **Bertrand's theorem from closure of the true orbits near every circular orbit.** Let `F > 0`
be `C⁴` on `(0, ∞)` with every circular orbit stable (`3 + r F'(r)/F(r) > 0`). If about every
circular orbit (radius `r₀`) every solution of the normalized Binet equation
`v'' + v = F(r₀/v) / (F(r₀) v²)` staying within some `ρ(r₀) > 0` of `v = 1` is closed (period
`2π m`, `m` a positive integer), then `F = k / r²` or `F = k r`. No linearized-closure,
isochrony or amplitude-expansion hypothesis is used. -/
theorem bertrand_of_all_orbit_closure {F : ℝ → ℝ}
    (hF : ∀ r, 0 < r → 0 < F r) (hF4 : ContDiffOn ℝ 4 F (Ioi 0))
    (hstable : ∀ r, 0 < r → 0 < 3 + r * deriv F r / F r)
    (hclosed : ∀ r₀, 0 < r₀ → ∃ ρ > 0, ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' ((F r₀)⁻¹ * F (r₀ * (u θ)⁻¹) * ((u θ)⁻¹) ^ 2 - u θ) θ) →
      (∀ θ, |u θ - 1| < ρ) → ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    ∃ k : ℝ, 0 < k ∧
      ((∀ r : ℝ, 0 < r → F r = k / r ^ (2 : ℕ)) ∨ (∀ r : ℝ, 0 < r → F r = k * r)) := by
  have hderiv : ∀ r, 0 < r → HasDerivAt F (deriv F r) r := fun r hr =>
    ((hF4.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
  have hcont : ContinuousOn (deriv F) (Ioi 0) :=
    hF4.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hclose : ∀ r, 0 < r →
      ∃ q : ℚ, Real.pi / Real.sqrt (3 + r * deriv F r / F r) = q * Real.pi := by
    intro r hr
    obtain ⟨ρ, hρ, hcl⟩ := hclosed r hr
    exact binet_closure_at_radius hr (hF r hr) hF4 (hstable r hr) hρ hcl
  obtain ⟨ρ, hρ, hcl⟩ := hclosed 1 one_pos
  refine bertrand_of_orbit_closure (F' := deriv F) (c := (F 1)⁻¹) hF hderiv hcont hstable hclose
    (inv_mul_cancel₀ (hF 1 one_pos).ne') hρ fun u u' hu hu' hnear => hcl u u' hu (fun θ => ?_) hnear
  rw [one_mul]; exact hu' θ

/-- **Kepler orbits close.** Every solution of `u'' + u = 1` (the normalized Binet equation of the
inverse-square law) is `2π`-periodic: the closure hypothesis of CM-11.15 holds for `J ≡ 1`. -/
theorem kepler_binet_orbits_closed (u u' : ℝ → ℝ) (hu : ∀ θ, HasDerivAt u (u' θ) θ)
    (hu' : ∀ θ, HasDerivAt u' (1 - u θ) θ) : Function.Periodic u (2 * π) := by
  set A := u 0 - 1 with hA
  set B := u' 0 with hB
  have hd : ∀ θ, HasDerivAt (fun θ => u θ - 1 - (A * cos θ + B * sin θ))
      (u' θ - (A * -sin θ + B * cos θ)) θ := fun θ =>
    ((hu θ).sub_const 1).sub (((hasDerivAt_cos θ).const_mul A).add ((hasDerivAt_sin θ).const_mul B))
  have he : ∀ θ, HasDerivAt (fun θ => u' θ - (-A * sin θ + B * cos θ))
      ((1 - u θ) - (-A * cos θ + B * -sin θ)) θ := fun θ =>
    (hu' θ).sub (((hasDerivAt_sin θ).const_mul (-A)).add ((hasDerivAt_cos θ).const_mul B))
  set G : ℝ → ℝ := fun θ => (u θ - 1 - (A * cos θ + B * sin θ)) * (u θ - 1 - (A * cos θ + B * sin θ))
    + (u' θ - (-A * sin θ + B * cos θ)) * (u' θ - (-A * sin θ + B * cos θ)) with hG_def
  have hG : ∀ θ, HasDerivAt G 0 θ := fun θ =>
    (((hd θ).mul (hd θ)).add ((he θ).mul (he θ))).congr_deriv (by ring)
  have hG0 : G 0 = 0 := by simp [hG_def, hA, hB]
  have hz : ∀ θ, u θ - 1 - (A * cos θ + B * sin θ) = 0 := by
    intro θ
    have h1 : G θ = 0 := by
      rw [is_const_of_deriv_eq_zero (fun x => (hG x).differentiableAt) (fun x => (hG x).deriv) θ 0,
        hG0]
    simp only [hG_def] at h1
    have hdd : (u θ - 1 - (A * cos θ + B * sin θ)) * (u θ - 1 - (A * cos θ + B * sin θ)) = 0 := by
      nlinarith [mul_self_nonneg (u θ - 1 - (A * cos θ + B * sin θ)),
        mul_self_nonneg (u' θ - (-A * sin θ + B * cos θ))]
    exact mul_self_eq_zero.1 hdd
  intro θ
  have h1 := hz (θ + 2 * π)
  have h2 := hz θ
  rw [cos_add_two_pi, sin_add_two_pi] at h1
  linarith

end Coelestis.ClassicalMechanics
