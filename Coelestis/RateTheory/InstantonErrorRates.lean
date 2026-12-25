import Coelestis.RateTheory.InstantonPeriodicGYLimit

/-!
# Error rates for the Gel'fand–Yaglom limits (RT-13)

Theory. When the potential `W` of the Jacobi equation `m ÿ = W y` is Lipschitz on `[0, 2L]`,
the Störmer scheme converges at first order in the bead spacing `Δτ`: both the value `Y_{N+1}`
and the difference quotient `(Y_{N+2} − Y_{N+1})/Δτ` are within `C Δτ` of `y(L)` and `ẏ(L)`.
Consequently the Dirichlet determinant ratio is within `C/(N + 1)` of `y(L)/L`, and the
normalised periodic determinant within `C Δτ` of `tr M(L) − 2`.

Setting and assumptions (explicit hypotheses): `m > 0`, `L > 0`, `W` continuous and Lipschitz
with constant `ℓ` on `[0, 2L]`; the solutions are given functions with `HasDerivAt` hypotheses
on `ℝ`. The constants `C` are produced by the proofs from bounds on `W`, `y`, `ẏ` over
`[0, 2L]` (stated existentially; they do not depend on `N`).

Contents.
* `stormer_rate`: `|Y_{N+1} − y(L)| ≤ C Δτ` and `|(Y_{N+2} − Y_{N+1})/Δτ − ẏ(L)| ≤ C Δτ`.
* `gelfand_yaglom_rate`: `|det J_N / det J_N⁰ − y(L)/L| ≤ C/(N + 1)`.
* `periodic_gelfand_yaglom_rate`: `|(Δτ²/m)ⁿ det C_n − (tr M(L) − 2)| ≤ C Δτ`, `Δτ = L/n`.

Not covered here: second-order rates. The `O(Δτ²)` Gel'fand–Yaglom rates for `W ∈ C²` are in
`InstantonSecondOrderRate`, and the relative error `O(ħ)` of the one-dimensional Laplace
asymptotics is in `InstantonLaplaceError`.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix

namespace Coelestis.RateTheory

/-- **First-order rate of the Störmer scheme** with data `(y(0), y(0) + Δτ ẏ(0))`,
`Δτ = L/(N + 1)`, for Lipschitz `W`. -/
theorem stormer_rate (m L ℓ : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t)
    (hLip : ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L), |W s - W t| ≤ ℓ * |s - t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1) - y L| ≤
          C * (L / (N + 1)) ∧
        |(stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 2) -
            stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1)) / (L / (N + 1)) -
            y' L| ≤ C * (L / (N + 1)) := by
  have hyCont : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have hy'Cont : Continuous y' := continuous_iff_continuousAt.2 fun t => (hy' t).continuousAt
  have hIcc : IsCompact (Icc (0 : ℝ) (2 * L)) := isCompact_Icc
  obtain ⟨Gb, hGb⟩ := hIcc.exists_bound_of_continuousOn
    (show Continuous fun t => W t * y t / m by fun_prop).continuousOn
  obtain ⟨Cb, hCb⟩ := hIcc.exists_bound_of_continuousOn hW.continuousOn
  obtain ⟨Y0b, hY0b⟩ := hIcc.exists_bound_of_continuousOn hyCont.continuousOn
  obtain ⟨Y1b, hY1b⟩ := hIcc.exists_bound_of_continuousOn hy'Cont.continuousOn
  set G : ℝ := max Gb 0 with hGdef
  set Cw : ℝ := max Cb 0 with hCwdef
  set Y0 : ℝ := max Y0b 0 with hY0def
  set Y1 : ℝ := max Y1b 0 with hY1def
  set ℓ' : ℝ := max ℓ 0 with hℓ'
  have hG0 : 0 ≤ G := le_max_right _ _
  have hCw0 : 0 ≤ Cw := le_max_right _ _
  have hY00 : 0 ≤ Y0 := le_max_right _ _
  have hY10 : 0 ≤ Y1 := le_max_right _ _
  have hℓ'0 : 0 ≤ ℓ' := le_max_right _ _
  have hBd : ∀ (f : ℝ → ℝ) (B : ℝ), (∀ s ∈ Icc 0 (2 * L), ‖f s‖ ≤ B) →
      ∀ s ∈ Icc 0 (2 * L), |f s| ≤ max B 0 := fun f B h s hs => by
    rw [← Real.norm_eq_abs]; exact (h s hs).trans (le_max_left _ _)
  have hG : ∀ s ∈ Icc 0 (2 * L), |W s * y s / m| ≤ G := hBd _ _ hGb
  have hCw : ∀ s ∈ Icc 0 (2 * L), |W s| ≤ Cw := hBd _ _ hCb
  have hY0 : ∀ s ∈ Icc 0 (2 * L), |y s| ≤ Y0 := hBd _ _ hY0b
  have hY1 : ∀ s ∈ Icc 0 (2 * L), |y' s| ≤ Y1 := hBd _ _ hY1b
  -- `y` is Lipschitz on `[0, 2L]`.
  have hyLip : ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L), |y s - y t| ≤ Y1 * |s - t| := by
    intro s hs t ht
    have h := (convex_Icc (0 : ℝ) (2 * L)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := y) (f' := y') (fun x _ => (hy x).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hY1 x hx) ht hs
    simpa [Real.norm_eq_abs] using h
  -- Hence `ÿ = W y/m` is Lipschitz with constant `G₁`.
  set G₁ : ℝ := (Cw * Y1 + Y0 * ℓ') / m with hG₁
  have hG₁0 : 0 ≤ G₁ := by positivity
  have hgLip : ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L),
      |W s * y s / m - W t * y t / m| ≤ G₁ * |s - t| := by
    intro s hs t ht
    have hEq : W s * y s / m - W t * y t / m = (W s * (y s - y t) + y t * (W s - W t)) / m := by
      ring
    rw [hEq, abs_div, abs_of_pos hm, div_le_iff₀ hm]
    have h1 : |W s * (y s - y t)| ≤ Cw * (Y1 * |s - t|) := by
      rw [abs_mul]; exact mul_le_mul (hCw s hs) (hyLip s hs t ht) (abs_nonneg _) hCw0
    have h2 : |y t * (W s - W t)| ≤ Y0 * (ℓ' * |s - t|) := by
      rw [abs_mul]
      refine mul_le_mul (hY0 t ht) ((hLip s hs t ht).trans ?_) (abs_nonneg _) hY00
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    calc |W s * (y s - y t) + y t * (W s - W t)| ≤ |W s * (y s - y t)| + |y t * (W s - W t)| :=
          abs_add_le _ _
      _ ≤ Cw * (Y1 * |s - t|) + Y0 * (ℓ' * |s - t|) := add_le_add h1 h2
      _ = G₁ * |s - t| * m := by rw [hG₁]; field_simp
  set K : ℝ := Real.exp (2 * (Cw / m) * L ^ 2) with hK
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  refine ⟨max (L * G * K + 2 * L ^ 2 * K * G₁) (G * K + G + 2 * L * K * G₁), by positivity,
    fun N => ?_⟩
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  have hΔ0 : 0 ≤ L / (N + 1) := (div_pos hL hNpos).le
  have hB := stormer_error_bound m L N W y y' G Cw (G₁ * (L / (N + 1))) hm hL hy hy' hG hCw
    (fun s hs t ht hst => (hgLip s hs t ht).trans (mul_le_mul_of_nonneg_left hst hG₁0))
    (by positivity)
  constructor
  · refine hB.1.trans ?_
    rw [← hK]
    calc L * G * K * (L / (N + 1)) + 2 * L ^ 2 * K * (G₁ * (L / (N + 1))) =
          (L * G * K + 2 * L ^ 2 * K * G₁) * (L / (N + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ0
  · refine hB.2.trans ?_
    rw [← hK]
    calc (G * K + G) * (L / (N + 1)) + 2 * L * K * (G₁ * (L / (N + 1))) =
          (G * K + G + 2 * L * K * G₁) * (L / (N + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hΔ0

/-- **Rate for the Dirichlet Gel'fand–Yaglom limit**: `|det J_N / det J_N⁰ − y(L)/L| ≤ C/(N+1)`
for Lipschitz `W`. -/
theorem gelfand_yaglom_rate (m L ℓ : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) (hy0 : y 0 = 0) (hy'0 : y' 0 = 1)
    (hLip : ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L), |W s - W t| ≤ ℓ * |s - t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |(jacobiMatrix N m (L / (N + 1)) W).det / (jacobiMatrix N m (L / (N + 1)) (fun _ => 0)).det -
        y L / L| ≤ C / (N + 1) := by
  obtain ⟨C, hC0, hC⟩ := stormer_rate m L ℓ W y y' hm hL hW hy hy' hLip
  refine ⟨C, hC0, fun N => ?_⟩
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  have hΔ : L / (N + 1) ≠ 0 := (div_pos hL hNpos).ne'
  rw [jacobi_det_ratio m _ W hm.ne' hΔ N]
  have hS : gyScheme (L / (N + 1)) m W (N + 1) =
      stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1) := by
    rw [gyScheme_eq_stormer, hy0, hy'0]
    have h := stormer_linear (L / (N + 1)) m W (L / (N + 1)) 0 1 0 0 (N + 1)
    simp only [mul_zero, add_zero, mul_one, zero_add] at h ⊢
    rw [h]
    have h00 : stormer (L / (N + 1)) m W 0 0 (N + 1) = 0 := by
      have h2 := stormer_linear (L / (N + 1)) m W 2 0 0 0 0 (N + 1)
      simp only [mul_zero, add_zero] at h2
      linarith
    rw [h00, add_zero]
  have hLΔ : ((N : ℝ) + 1) * (L / (N + 1)) = L := by field_simp
  rw [hLΔ, hS, ← sub_div, abs_div, abs_of_pos hL, div_le_div_iff₀ hL hNpos]
  have := (hC N).1
  calc |stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1) - y L| * (N + 1) ≤
        C * (L / (N + 1)) * (N + 1) := mul_le_mul_of_nonneg_right this hNpos.le
    _ = C * L := by field_simp

/-- **Rate for the periodic Gel'fand–Yaglom limit**: with `n = N + 3` and `Δτ = L/n`,
`|(Δτ²/m)ⁿ det C_n − (tr M(L) − 2)| ≤ C Δτ` for Lipschitz `W`. -/
theorem periodic_gelfand_yaglom_rate (m L ℓ : ℝ) (W u u' v v' : ℝ → ℝ) (hm : 0 < m)
    (hL : 0 < L) (hW : Continuous W) (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t) (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1)
    (hLip : ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L), |W s - W t| ≤ ℓ * |s - t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |((L / (N + 3)) ^ 2 / m) ^ (N + 3) * (periodicJacobiMatrix (N + 3) m (L / (N + 3)) W).det -
        ((monodromy u u' v v' L).trace - 2)| ≤ C * (L / (N + 3)) := by
  obtain ⟨Cu, hCu0, hCu⟩ := stormer_rate m L ℓ W u u' hm hL hW hu hu' hLip
  obtain ⟨Cv, hCv0, hCv⟩ := stormer_rate m L ℓ W v v' hm hL hW hv hv' hLip
  refine ⟨Cu + Cv, by positivity, fun N => ?_⟩
  have hΔ : L / (((N + 2 : ℕ) : ℝ) + 1) = L / (N + 3) := by push_cast; ring_nf
  have hΔ0 : L / ((N : ℝ) + 3) ≠ 0 := (div_pos hL (by positivity)).ne'
  have hU := (hCu (N + 2)).1
  have hV := (hCv (N + 2)).2
  rw [hΔ] at hU hV
  simp only [hu0, hu'0, hv0, hv'0, mul_zero, add_zero, zero_add, mul_one] at hU hV
  rw [periodic_det_fundamental m _ W hm.ne' hΔ0 N, monodromy, trace_fin_two_of]
  have hLin := fun j => stormer_linear (L / (N + 3)) m W (L / (N + 3)) 0 1 0 0 j
  simp only [mul_zero, add_zero, mul_one] at hLin
  have h00 : ∀ j, stormer (L / (N + 3)) m W 0 0 j = 0 := by
    intro j
    have h := stormer_linear (L / (N + 3)) m W 2 0 0 0 0 j
    simp only [mul_zero, add_zero] at h
    linarith
  rw [show N + 2 + 2 = N + 4 by rfl, show N + 2 + 1 = N + 3 by rfl, hLin, hLin, h00, h00]
    at hV
  rw [show N + 2 + 1 = N + 3 by rfl] at hU
  have hQ : (L / (N + 3) * stormer (L / (N + 3)) m W 0 1 (N + 4) + 0 -
      (L / (N + 3) * stormer (L / (N + 3)) m W 0 1 (N + 3) + 0)) / (L / (N + 3)) =
      stormer (L / (N + 3)) m W 0 1 (N + 4) - stormer (L / (N + 3)) m W 0 1 (N + 3) := by
    field_simp
    ring
  rw [hQ] at hV
  calc |stormer (L / (N + 3)) m W 1 1 (N + 3) +
        (stormer (L / (N + 3)) m W 0 1 (N + 4) - stormer (L / (N + 3)) m W 0 1 (N + 3)) - 2 -
        (u L + v' L - 2)|
      = |(stormer (L / (N + 3)) m W 1 1 (N + 3) - u L) +
        ((stormer (L / (N + 3)) m W 0 1 (N + 4) - stormer (L / (N + 3)) m W 0 1 (N + 3)) -
          v' L)| := by ring_nf
    _ ≤ |stormer (L / (N + 3)) m W 1 1 (N + 3) - u L| +
        |(stormer (L / (N + 3)) m W 0 1 (N + 4) - stormer (L / (N + 3)) m W 0 1 (N + 3)) -
          v' L| := abs_add_le _ _
    _ ≤ Cu * (L / (N + 3)) + Cv * (L / (N + 3)) := add_le_add hU hV
    _ = (Cu + Cv) * (L / (N + 3)) := by ring

end Coelestis.RateTheory
