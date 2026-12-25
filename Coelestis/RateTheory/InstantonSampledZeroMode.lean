import Coelestis.RateTheory.InstantonPeriodicGY

/-!
# The near-zero mode of the sampled periodic bounce (RT-13)

Theory. The continuum fluctuation operator `−m d²/dτ² + V''(q(τ))` of a periodic instanton `q`
has the exact zero mode `q̇`. For the ring polymer with `n` beads sampled from `q`, the periodic
fluctuation matrix `J_n` (diagonal `2m/Δτ² + V''(q(kΔτ))`, off-diagonal `−m/Δτ²`, cyclic) has
no exact zero mode, but the discrete translation vector `u_k = x_{k+1} − x_k` is an approximate
one: `‖J_n u‖ ≤ ε ‖u‖` for every `ε > 0` once `n` is large. With RT-13.38 this gives an
eigenvalue `λ_n → 0` and `det J_n = λ_n det' J_n`.

Setting and assumptions (explicit hypotheses): `m > 0`, period `P > 0`; `q` with
`q̇ = q'`, `m q̈' = V'(q)` on `ℝ` (`V' = V1` with derivative `V'' = V2` continuous); `q` is
`P`-periodic and `q'` does not vanish on all of `[0, P]`. Beads `x_k = q(kΔτ)`,
`Δτ = P/n`, `n = N + 3`. `J_n` is `periodicJacobiMatrix` with the potential
`W(τ) = V''(q(τ − Δτ))`, which puts `V''(q(kΔτ))` at bead `k`.

Proof sketch. `(J u)_k` is a second difference of `D(τ) = q(τ + Δτ) − q(τ)`. Its consistency
error is `O(Δτ · ω)` with `ω` a modulus of continuity of `(V'(q))'` (second-difference
Taylor bound), and the linearisation error of `V'` is `O(Δτ · ω')` with `ω'` a modulus of
`V''`. So `‖J u‖² ≤ P Δτ ρ²` with `ρ → 0`. Meanwhile `‖u‖²/Δτ → ∫_0^P q̇² > 0`
(ring-polymer Riemann sum, `ringPolymerAction_tendsto`).

Contents.
* `cycNext`, `cycPrev`, `cyclicTridiag_mulVec`: `(C v)_i = d_i v_i + b (v_{i+1} + v_{i−1})`
  cyclically.
* `near_zero_component`: the bound for one component.
* `sampled_bounce_near_zero_mode`: `u ≠ 0` and `(J u)·(J u) ≤ ε² (u·u)` eventually.
* `sampled_bounce_small_eigenvalue`: eventually an eigenvalue `λ` with `|λ| ≤ ε` and
  `det J_n = λ · det' J_n`.

Not covered: identification of `J_n` with `1/Δτ` times the Hessian of `ringPolymerAction`
(it is that matrix by inspection; the Hessian computation is not formalised); the global
smoothness of the periodic continuation of a particular `IsBounce` solution (assumed here
through the hypotheses on `q`).

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix

namespace Coelestis.RateTheory

/-- The next index on the cycle `0, …, n − 1`. -/
def cycNext (n i : ℕ) : ℕ := if i + 1 = n then 0 else i + 1

/-- The previous index on the cycle `0, …, n − 1`. -/
def cycPrev (n i : ℕ) : ℕ := if i = 0 then n - 1 else i - 1

theorem sum_ite_val_eq (n c : ℕ) (hc : c < n) (x : ℝ) :
    ∑ j : Fin n, (if (j : ℕ) = c then x else 0) = x := by
  rw [Finset.sum_eq_single ⟨c, hc⟩]
  · simp
  · intro j _ hj
    rw [if_neg]
    exact fun h => hj (Fin.ext h)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of the cyclic tridiagonal matrix on a vector. -/
theorem cyclicTridiag_mulVec (k : ℕ) (d : ℕ → ℝ) (b : ℝ) (f : ℕ → ℝ) (i : Fin (k + 3)) :
    (cyclicTridiag (k + 3) d b *ᵥ fun j => f j) i =
      d i * f i + b * (f (cycNext (k + 3) i) + f (cycPrev (k + 3) i)) := by
  have hi := i.isLt
  have hEntry : ∀ j : Fin (k + 3), cyclicTridiag (k + 3) d b i j * f j =
      (if (j : ℕ) = i then d i * f i else 0) +
      (if (j : ℕ) = cycNext (k + 3) i then b * f (cycNext (k + 3) i) else 0) +
      (if (j : ℕ) = cycPrev (k + 3) i then b * f (cycPrev (k + 3) i) else 0) := by
    intro j
    have hj := j.isLt
    by_cases h0 : (i : ℕ) = j
    · have hN : (j : ℕ) ≠ cycNext (k + 3) i := by unfold cycNext; split_ifs <;> omega
      have hP : (j : ℕ) ≠ cycPrev (k + 3) i := by unfold cycPrev; split_ifs <;> omega
      rw [if_pos h0.symm, if_neg hN, if_neg hP]
      simp only [cyclicTridiag, h0, ↓reduceIte]
      ring
    · by_cases hn : (j : ℕ) = cycNext (k + 3) i
      · have hP : (j : ℕ) ≠ cycPrev (k + 3) i := by
          unfold cycNext at hn; unfold cycPrev; split_ifs at hn ⊢ <;> omega
        rw [if_neg (Ne.symm h0), if_pos hn, if_neg hP]
        have hAdj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = k + 3) ∨
            ((j : ℕ) = 0 ∧ (i : ℕ) + 1 = k + 3) := by
          unfold cycNext at hn; split_ifs at hn <;> omega
        simp only [cyclicTridiag, if_neg h0, if_pos hAdj, ← hn]
        ring
      · by_cases hp : (j : ℕ) = cycPrev (k + 3) i
        · rw [if_neg (Ne.symm h0), if_neg hn, if_pos hp]
          have hAdj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = k + 3) ∨
              ((j : ℕ) = 0 ∧ (i : ℕ) + 1 = k + 3) := by
            unfold cycPrev at hp; split_ifs at hp <;> omega
          simp only [cyclicTridiag, if_neg h0, if_pos hAdj, ← hp]
          ring
        · rw [if_neg (Ne.symm h0), if_neg hn, if_neg hp]
          have hAdj : ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = k + 3) ∨
              ((j : ℕ) = 0 ∧ (i : ℕ) + 1 = k + 3)) := by
            unfold cycNext at hn; unfold cycPrev at hp
            split_ifs at hn hp <;> omega
          simp only [cyclicTridiag, if_neg h0, if_neg hAdj]
          ring
  have hNlt : cycNext (k + 3) i < k + 3 := by unfold cycNext; split_ifs <;> omega
  have hPlt : cycPrev (k + 3) i < k + 3 := by unfold cycPrev; split_ifs <;> omega
  rw [mulVec, dotProduct]
  simp_rw [hEntry]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ite_val_eq _ _ hi,
    sum_ite_val_eq _ _ hNlt, sum_ite_val_eq _ _ hPlt]
  ring

/-- **One component of `J u`.** With `D(s) = q(s + Δ) − q(s)`, the combination
`(2m/Δ² + V''(q t)) D(t) − (m/Δ²)(D(t + Δ) + D(t − Δ))` is at most `Δ (2m ω₁ + Q₁ ω₂)`. -/
theorem near_zero_component (m Δ t ω₁ ω₂ Q₁ : ℝ) (q q' V1 V2 : ℝ → ℝ) (hm : 0 < m)
    (hΔ : 0 < Δ) (hq : ∀ s, HasDerivAt q (q' s) s) (hq' : ∀ s, HasDerivAt q' (V1 (q s) / m) s)
    (hV1 : ∀ x, HasDerivAt V1 (V2 x) x) (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (hW1 : ∀ r ∈ Icc (t - Δ) (t + Δ),
      |V2 (q (r + Δ)) * q' (r + Δ) / m - V2 (q r) * q' r / m| ≤ ω₁)
    (hW2 : ∀ x ∈ uIcc (q t) (q (t + Δ)), |V2 x - V2 (q t)| ≤ ω₂)
    (hQ1 : |q (t + Δ) - q t| ≤ Q₁ * Δ) :
    |(2 * m / Δ ^ 2 + V2 (q t)) * (q (t + Δ) - q t) -
        m / Δ ^ 2 * ((q (t + Δ + Δ) - q (t + Δ)) + (q (t - Δ + Δ) - q (t - Δ)))| ≤
      Δ * (2 * m * ω₁ + Q₁ * ω₂) := by
  set y : ℝ → ℝ := fun s => q (s + Δ) - q s with hy
  set y' : ℝ → ℝ := fun s => q' (s + Δ) - q' s with hy'
  set g : ℝ → ℝ := fun s => V1 (q (s + Δ)) / m - V1 (q s) / m with hg
  set g' : ℝ → ℝ := fun s => V2 (q (s + Δ)) * q' (s + Δ) / m - V2 (q s) * q' s / m with hg'
  have hyD : ∀ s, HasDerivAt y (y' s) s := fun s =>
    (HasDerivAt.comp_add_const s Δ (hq (s + Δ))).sub (hq s)
  have hy'D : ∀ s, HasDerivAt y' (g s) s := fun s =>
    (HasDerivAt.comp_add_const s Δ (hq' (s + Δ))).sub (hq' s)
  have hVq : ∀ s, HasDerivAt (fun r => V1 (q r) / m) (V2 (q s) * q' s / m) s := fun s =>
    ((hV1 (q s)).comp s (hq s)).div_const m
  have hgD : ∀ s, HasDerivAt g (g' s) s := fun s =>
    (HasDerivAt.comp_add_const s Δ (hVq (s + Δ))).sub (hVq s)
  -- Modulus of `g` at scale `Δ`.
  have hgMod : ∀ s ∈ Icc (t - Δ) (t + Δ), |g s - g t| ≤ ω₁ * Δ := by
    intro s hs
    have h := (convex_Icc (t - Δ) (t + Δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := g') (fun x _ => (hgD x).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hW1 x hx)
      (⟨by linarith, by linarith⟩ : t ∈ Icc (t - Δ) (t + Δ)) hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hω₁)
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  have hSD := second_diff_bound y y' g t Δ (ω₁ * Δ) hΔ.le hyD hy'D hgMod
  -- Linearisation of `V'`.
  have hLin : |V1 (q (t + Δ)) - V1 (q t) - V2 (q t) * (q (t + Δ) - q t)| ≤
      ω₂ * |q (t + Δ) - q t| := by
    have h := (convex_uIcc (q t) (q (t + Δ))).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => V1 x - V2 (q t) * x) (f' := fun x => V2 x - V2 (q t))
      (fun x _ => ((hV1 x).sub ((hasDerivAt_id x).const_mul (V2 (q t)))).hasDerivWithinAt.congr_deriv
        (by simp))
      (fun x hx => by rw [Real.norm_eq_abs]; exact hW2 x hx) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    calc |V1 (q (t + Δ)) - V1 (q t) - V2 (q t) * (q (t + Δ) - q t)| =
          |V1 (q (t + Δ)) - V2 (q t) * q (t + Δ) - (V1 (q t) - V2 (q t) * q t)| := by ring_nf
      _ ≤ ω₂ * |q (t + Δ) - q t| := h
  have hΔ2 : Δ ^ 2 ≠ 0 := by positivity
  have hSplit : (2 * m / Δ ^ 2 + V2 (q t)) * (q (t + Δ) - q t) -
      m / Δ ^ 2 * ((q (t + Δ + Δ) - q (t + Δ)) + (q (t - Δ + Δ) - q (t - Δ))) =
      -(m / Δ ^ 2) * (y (t + Δ) - 2 * y t + y (t - Δ) - Δ ^ 2 * g t) -
        (V1 (q (t + Δ)) - V1 (q t) - V2 (q t) * (q (t + Δ) - q t)) := by
    simp only [hy, hg]
    field_simp
    ring
  rw [hSplit]
  have hmΔ : 0 ≤ m / Δ ^ 2 := by positivity
  calc |-(m / Δ ^ 2) * (y (t + Δ) - 2 * y t + y (t - Δ) - Δ ^ 2 * g t) -
        (V1 (q (t + Δ)) - V1 (q t) - V2 (q t) * (q (t + Δ) - q t))|
      ≤ |-(m / Δ ^ 2) * (y (t + Δ) - 2 * y t + y (t - Δ) - Δ ^ 2 * g t)| +
        |V1 (q (t + Δ)) - V1 (q t) - V2 (q t) * (q (t + Δ) - q t)| := abs_sub _ _
    _ ≤ m / Δ ^ 2 * (2 * (ω₁ * Δ) * Δ ^ 2) + ω₂ * (Q₁ * Δ) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hmΔ]
        exact add_le_add (mul_le_mul_of_nonneg_left hSD hmΔ)
          (hLin.trans (mul_le_mul_of_nonneg_left hQ1 hω₂))
    _ = Δ * (2 * m * ω₁ + Q₁ * ω₂) := by field_simp

/-- The sampled translation vector `u_k = x_{k+1} − x_k` of the ring `x_k = q(kΔτ)`. -/
noncomputable def sampledTranslation (N : ℕ) (P : ℝ) (q : ℝ → ℝ) : Fin (N + 1) → ℝ :=
  fun k => sampledPath N P q (k + 1) - sampledPath N P q k

/-- The periodic fluctuation matrix of the ring sampled from `q`, with `n = N + 3` beads and
`V''(q(kΔτ))` at bead `k`. -/
noncomputable def sampledFluctuation (N : ℕ) (m P : ℝ) (q V2 : ℝ → ℝ) :
    Matrix (Fin (N + 3)) (Fin (N + 3)) ℝ :=
  periodicJacobiMatrix (N + 3) m (P / (N + 3)) (fun τ => V2 (q (τ - P / (N + 3))))

set_option maxHeartbeats 1000000 in
/-- **Near-zero mode of the sampled periodic bounce.** For every `ε > 0`, once the ring is fine
enough the sampled translation vector is nonzero and `‖J u‖ ≤ ε ‖u‖`. -/
theorem sampled_bounce_near_zero_mode (m P : ℝ) (q q' V1 V2 : ℝ → ℝ) (hm : 0 < m)
    (hP : 0 < P) (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : ∀ t, HasDerivAt q' (V1 (q t) / m) t)
    (hV1 : ∀ x, HasDerivAt V1 (V2 x) x) (hV2 : Continuous V2) (hPer : Function.Periodic q P)
    (hMove : ∃ τ ∈ Icc 0 P, q' τ ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, sampledTranslation (N + 2) P q ≠ 0 ∧
      (sampledFluctuation N m P q V2 *ᵥ sampledTranslation (N + 2) P q) ⬝ᵥ
        (sampledFluctuation N m P q V2 *ᵥ sampledTranslation (N + 2) P q) ≤
        ε ^ 2 * (sampledTranslation (N + 2) P q ⬝ᵥ sampledTranslation (N + 2) P q) := by
  have hqC : Continuous q := continuous_iff_continuousAt.2 fun t => (hq t).continuousAt
  have hq'C : Continuous q' := continuous_iff_continuousAt.2 fun t => (hq' t).continuousAt
  have hPer0 : q P = q 0 := by simpa using hPer 0
  -- The zero-mode norm.
  set I : ℝ := ∫ τ in (0 : ℝ)..P, q' τ ^ 2 with hI
  have hIpos : 0 < I := by
    obtain ⟨τ, hτ, hne⟩ := hMove
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => (0 : ℝ)) (g := fun τ => q' τ ^ 2) hP continuousOn_const
      (hq'C.pow 2).continuousOn (fun x _ => sq_nonneg _)
      ⟨τ, hτ, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))⟩
    simpa using h
  have hc : ∀ N : ℕ, ((N + 2 : ℕ) : ℝ) + 1 = (N : ℝ) + 3 := fun N => by push_cast; ring
  have hS : Tendsto (fun N : ℕ => ∑ k : Fin (N + 3),
      sampledTranslation (N + 2) P q k ^ 2 / (P / ((N : ℝ) + 3))) atTop (𝓝 I) := by
    have h := ringPolymerAction_tendsto 2 0 P (fun _ => 0) q q' hP continuous_const
      hqC.continuousOn hq'C.continuousOn (fun τ _ => hq τ) hPer0
    have hLim : euclideanActionFrom 2 0 (fun _ => 0) q 0 P = I := by
      unfold euclideanActionFrom
      refine intervalIntegral.integral_congr fun τ _ => ?_
      simp [(hq τ).deriv]
    rw [hLim] at h
    have h2 := (tendsto_add_atTop_iff_nat 2).2 h
    refine h2.congr fun N => ?_
    unfold ringPolymerAction sampledTranslation
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc N]
    have hΔ : P / ((N : ℝ) + 3) ≠ 0 := (div_pos hP (by positivity)).ne'
    field_simp
    ring
  have hSev : ∀ᶠ N : ℕ in atTop, I / 2 < ∑ k : Fin (N + 3),
      sampledTranslation (N + 2) P q k ^ 2 / (P / ((N : ℝ) + 3)) :=
    hS.eventually (Ioi_mem_nhds (half_lt_self hIpos))
  -- Bounds on compact sets.
  set gg' : ℝ → ℝ := fun r => V2 (q r) * q' r / m with hgg'
  have hgg'C : Continuous gg' := by simp only [hgg']; fun_prop
  have hK : IsCompact (Icc (-P) (3 * P)) := isCompact_Icc
  obtain ⟨Q1b, hQ1b⟩ := hK.exists_bound_of_continuousOn hq'C.continuousOn
  obtain ⟨Qbb, hQbb⟩ := hK.exists_bound_of_continuousOn hqC.continuousOn
  set Q1 : ℝ := max Q1b 0 with hQ1def
  set Qb : ℝ := max Qbb 0 with hQbdef
  have hQ10 : 0 ≤ Q1 := le_max_right _ _
  have hQ1 : ∀ r ∈ Icc (-P) (3 * P), |q' r| ≤ Q1 := fun r hr => by
    rw [← Real.norm_eq_abs]; exact (hQ1b r hr).trans (le_max_left _ _)
  have hQb : ∀ r ∈ Icc (-P) (3 * P), |q r| ≤ Qb := fun r hr => by
    rw [← Real.norm_eq_abs]; exact (hQbb r hr).trans (le_max_left _ _)
  set ρ₀ : ℝ := ε * Real.sqrt (I / (2 * P)) with hρ₀
  have hρ₀pos : 0 < ρ₀ := mul_pos hε (Real.sqrt_pos.2 (by positivity))
  have hρ₀sq : ρ₀ ^ 2 = ε ^ 2 * (I / (2 * P)) := by
    rw [hρ₀, mul_pow, Real.sq_sqrt (by positivity)]
  set ε₁ : ℝ := ρ₀ / (4 * m) with hε₁
  set ε₂ : ℝ := ρ₀ / (2 * (Q1 + 1)) with hε₂
  have hε₁pos : 0 < ε₁ := by positivity
  have hε₂pos : 0 < ε₂ := by positivity
  obtain ⟨δ₁, hδ₁, hU1⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hgg'C.continuousOn) ε₁ hε₁pos
  have hK2 : IsCompact (Icc (-(Qb + 1)) (Qb + 1)) := isCompact_Icc
  obtain ⟨δ₂, hδ₂, hU2⟩ := Metric.uniformContinuousOn_iff.1
    (hK2.uniformContinuousOn_of_continuous hV2.continuousOn) ε₂ hε₂pos
  set δ : ℝ := min δ₁ (min δ₂ 1 / (Q1 + 1)) with hδ
  have hδpos : 0 < δ := lt_min hδ₁ (div_pos (lt_min hδ₂ one_pos) (by linarith))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (P / δ)
  filter_upwards [hSev, eventually_ge_atTop N₀] with N hSN hN
  set Δ : ℝ := P / ((N : ℝ) + 3) with hΔ
  have hN3 : (0 : ℝ) < N + 3 := by positivity
  have hΔpos : 0 < Δ := div_pos hP hN3
  have hnΔ : ((N : ℝ) + 3) * Δ = P := by rw [hΔ]; field_simp
  have hΔP : Δ ≤ P := by rw [← hnΔ]; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hΔδ : Δ < δ := by
    have h1 : P / δ < N + 3 := by
      have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [div_lt_iff₀ hδpos] at h1
    rw [hΔ, div_lt_iff₀ hN3]
    linarith
  have hΔδ₁ : Δ < δ₁ := lt_of_lt_of_le hΔδ (min_le_left _ _)
  have hQΔ : (Q1 + 1) * Δ < min δ₂ 1 := by
    have h := lt_of_lt_of_le hΔδ (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h
    linarith
  -- The vector `u` as samples of `D(τ) = q(τ + Δ) − q(τ)`.
  set f : ℕ → ℝ := fun j => q (j * Δ + Δ) - q (j * Δ) with hf
  have hu : sampledTranslation (N + 2) P q = fun k : Fin (N + 2 + 1) => f (k : ℕ) := by
    funext k
    unfold sampledTranslation
    rw [sampledPath_succ _ _ _ hPer0]
    simp only [sampledPath, hc N, hf]
    rw [show ((k : ℕ) + 1 : ℝ) * (P / ((N : ℝ) + 3)) = (k : ℕ) * Δ + Δ by rw [hΔ]; ring]
  have hJ : sampledFluctuation N m P q V2 =
      cyclicTridiag (N + 3) (fun k => 2 * m / Δ ^ 2 + V2 (q ((k + 1) * Δ - Δ))) (-(m / Δ ^ 2)) :=
    rfl
  -- Component bound.
  have hComp : ∀ k : Fin (N + 3),
      |(sampledFluctuation N m P q V2 *ᵥ sampledTranslation (N + 2) P q) k| ≤ Δ * ρ₀ := by
    intro k
    have hk := k.isLt
    set t : ℝ := (k : ℕ) * Δ with ht
    have ht0 : 0 ≤ t := by positivity
    have htP : t + Δ ≤ P := by
      rw [← hnΔ, ht]
      have : ((k : ℕ) : ℝ) + 1 ≤ N + 3 := by exact_mod_cast (show (k : ℕ) + 1 ≤ N + 3 by omega)
      nlinarith
    rw [hu, hJ, cyclicTridiag_mulVec]
    have hd : 2 * m / Δ ^ 2 + V2 (q ((((k : ℕ) : ℝ) + 1) * Δ - Δ)) = 2 * m / Δ ^ 2 + V2 (q t) := by
      rw [show (((k : ℕ) : ℝ) + 1) * Δ - Δ = t by rw [ht]; ring]
    have hfk : f k = q (t + Δ) - q t := rfl
    have hNext : f (cycNext (N + 3) k) = q (t + Δ + Δ) - q (t + Δ) := by
      unfold cycNext
      split_ifs with h
      · have hk' : ((k : ℕ) : ℝ) = N + 2 := by
          have : (k : ℕ) = N + 2 := by omega
          rw [this]; push_cast; ring
        have hP' : t + Δ = P := by rw [ht, hk', ← hnΔ]; ring
        simp only [hf, Nat.cast_zero, zero_mul, zero_add]
        rw [hP', show P + Δ = Δ + P by ring, hPer Δ, hPer0]
      · simp only [hf]
        push_cast
        rw [show (((k : ℕ) : ℝ) + 1) * Δ = t + Δ by rw [ht]; ring]
    have hPrev : f (cycPrev (N + 3) k) = q (t - Δ + Δ) - q (t - Δ) := by
      unfold cycPrev
      split_ifs with h
      · have ht' : t = 0 := by rw [ht, h]; simp
        simp only [hf]
        rw [ht', show (N + 3 - 1 : ℕ) = N + 2 by omega]
        push_cast
        have e1 : ((N : ℝ) + 2) * Δ + Δ = P := by rw [← hnΔ]; ring
        have e2 : ((N : ℝ) + 2) * Δ = -Δ + P := by rw [← hnΔ]; ring
        rw [e1, e2, hPer (-Δ), hPer0]
        ring_nf
      · simp only [hf]
        rw [Nat.cast_sub (by omega : 1 ≤ (k : ℕ))]
        push_cast
        rw [show (((k : ℕ) : ℝ) - 1) * Δ = t - Δ by rw [ht]; ring,
          show t - Δ + Δ = t by ring]
    rw [hNext, hPrev]
    have hForm : (2 * m / Δ ^ 2 + V2 (q ((((k : ℕ) : ℝ) + 1) * Δ - Δ))) * f k +
        -(m / Δ ^ 2) * ((q (t + Δ + Δ) - q (t + Δ)) + (q (t - Δ + Δ) - q (t - Δ))) =
        (2 * m / Δ ^ 2 + V2 (q t)) * (q (t + Δ) - q t) -
          m / Δ ^ 2 * ((q (t + Δ + Δ) - q (t + Δ)) + (q (t - Δ + Δ) - q (t - Δ))) := by
      rw [hd, hfk]; ring
    refine (le_of_eq (congrArg abs hForm)).trans ?_
    have hMemK : ∀ r, -P ≤ r → r ≤ 3 * P → r ∈ Icc (-P) (3 * P) := fun r h1 h2 => ⟨h1, h2⟩
    have hW1 : ∀ r ∈ Icc (t - Δ) (t + Δ),
        |V2 (q (r + Δ)) * q' (r + Δ) / m - V2 (q r) * q' r / m| ≤ ε₁ := by
      intro r hr
      have h := hU1 (r + Δ) (hMemK _ (by linarith [hr.1]) (by linarith [hr.2]))
        r (hMemK _ (by linarith [hr.1]) (by linarith [hr.2]))
        (by rw [Real.dist_eq, show r + Δ - r = Δ by ring, abs_of_pos hΔpos]; exact hΔδ₁)
      rw [Real.dist_eq] at h
      exact h.le
    have hQ1t : |q (t + Δ) - q t| ≤ Q1 * Δ := by
      have h := (convex_Icc t (t + Δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := q) (f' := q') (fun x _ => (hq x).hasDerivWithinAt)
        (fun x hx => by
          rw [Real.norm_eq_abs]
          exact hQ1 x (hMemK _ (by linarith [hx.1]) (by linarith [hx.2])))
        (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show t + Δ - t = Δ by ring,
        abs_of_pos hΔpos] at h
      exact h
    have hW2 : ∀ x ∈ uIcc (q t) (q (t + Δ)), |V2 x - V2 (q t)| ≤ ε₂ := by
      intro x hx
      have hxq : |x - q t| ≤ |q (t + Δ) - q t| := abs_sub_left_of_mem_uIcc hx
      have hsmall : |x - q t| < min δ₂ 1 := by
        refine lt_of_le_of_lt (hxq.trans hQ1t) (lt_of_le_of_lt ?_ hQΔ)
        exact mul_le_mul_of_nonneg_right (by linarith) hΔpos.le
      have hqt := hQb t (hMemK _ (by linarith) (by linarith))
      have hxK : x ∈ Icc (-(Qb + 1)) (Qb + 1) := by
        have h1 := lt_of_lt_of_le hsmall (min_le_right _ _)
        rw [abs_lt] at h1
        rw [abs_le] at hqt
        exact ⟨by linarith, by linarith⟩
      have hqK : q t ∈ Icc (-(Qb + 1)) (Qb + 1) := by
        rw [abs_le] at hqt
        exact ⟨by linarith, by linarith⟩
      have h := hU2 x hxK (q t) hqK
        (by rw [Real.dist_eq]; exact lt_of_lt_of_le hsmall (min_le_left _ _))
      rw [Real.dist_eq] at h
      exact h.le
    have hB := near_zero_component m Δ t ε₁ ε₂ Q1 q q' V1 V2 hm hΔpos hq hq' hV1
      hε₁pos.le hε₂pos.le hW1 hW2 hQ1t
    refine hB.trans (mul_le_mul_of_nonneg_left ?_ hΔpos.le)
    clear hB hW1 hW2 hQ1t hForm hNext hPrev hfk hd
    have h1 : 2 * m * ε₁ = ρ₀ / 2 := by rw [hε₁]; field_simp; ring
    have h2 : Q1 * ε₂ ≤ ρ₀ / 2 := by
      rw [hε₂, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  -- Sums.
  set u := sampledTranslation (N + 2) P q with hudef
  set Ju := sampledFluctuation N m P q V2 *ᵥ u with hJu
  have hJuJu : Ju ⬝ᵥ Ju ≤ P * Δ * ρ₀ ^ 2 := by
    rw [dotProduct]
    calc ∑ k, Ju k * Ju k ≤ ∑ _k : Fin (N + 3), (Δ * ρ₀) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hComp k) 2
      _ = ((N : ℝ) + 3) * (Δ * ρ₀) ^ 2 := by simp
      _ = P * Δ * ρ₀ ^ 2 := by rw [← hnΔ]; ring
  have huu : u ⬝ᵥ u = Δ * ∑ k : Fin (N + 3), u k ^ 2 / Δ := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  have huuPos : Δ * (I / 2) < u ⬝ᵥ u := by
    rw [huu]; exact mul_lt_mul_of_pos_left hSN hΔpos
  refine ⟨fun h0 => ?_, ?_⟩
  · have h00 : sampledTranslation (N + 2) P q = 0 := h0
    have : sampledTranslation (N + 2) P q ⬝ᵥ sampledTranslation (N + 2) P q = 0 := by
      rw [h00]; simp
    have hpos : 0 < Δ * (I / 2) := by positivity
    linarith
  · calc Ju ⬝ᵥ Ju ≤ P * Δ * ρ₀ ^ 2 := hJuJu
      _ = ε ^ 2 * (Δ * (I / 2)) := by rw [hρ₀sq]; field_simp
      _ ≤ ε ^ 2 * (u ⬝ᵥ u) := mul_le_mul_of_nonneg_left huuPos.le (by positivity)

/-- **Small eigenvalue of the sampled ring.** For every `ε > 0`, once the ring is fine enough
the periodic fluctuation matrix has an eigenvalue `λ` with `|λ| ≤ ε`, and
`det J_n = λ · det' J_n` (removal of the near-zero translation mode). -/
theorem sampled_bounce_small_eigenvalue (m P : ℝ) (q q' V1 V2 : ℝ → ℝ) (hm : 0 < m)
    (hP : 0 < P) (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : ∀ t, HasDerivAt q' (V1 (q t) / m) t)
    (hV1 : ∀ x, HasDerivAt V1 (V2 x) x) (hV2 : Continuous V2) (hPer : Function.Periodic q P)
    (hMove : ∃ τ ∈ Icc 0 P, q' τ ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ i,
      |(periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))).eigenvalues i| ≤ ε ∧
      (sampledFluctuation N m P q V2).det =
        (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))).eigenvalues i *
        primedDet (periodicJacobi_isHermitian (N + 3) m (P / (N + 3))
          (fun τ => V2 (q (τ - P / (N + 3))))) i := by
  filter_upwards [sampled_bounce_near_zero_mode m P q q' V1 V2 hm hP hq hq' hV1 hV2 hPer hMove
    ε hε] with N hN
  exact det_eq_small_eigenvalue_mul_primedDet _ _ _ ε hε.le hN.1 hN.2

end Coelestis.RateTheory
