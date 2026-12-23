import Coelestis.MaterialsResponse.WeissMolecularField
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# MR-30 · Néel two-sublattice mean-field antiferromagnet (proof)

Proofs of the statements in `CoelestisStatements/MaterialsResponse/NeelAntiferromagnet.lean`,
under the same names. Normalization: `n / 2` spin-½ moments `μ` per volume on each sublattice,
local fields `H − γ M_B` and `H − γ M_A`, `C = n μ² / k_B`, `T_N = γ C / 2`. Catalogue id MR-30.

**Proof sketch.**
* *Néel temperature.* With `M_B = −M_A = −m` and `H = 0`, the `A` equation is MR-04's Weiss
  equation for `n / 2` moments with molecular-field constant `+γ`, and the `B` equation is its
  mirror image (`tanh` is odd). MR-04's `weiss_spontaneous_iff` gives a non-zero solution iff
  `T < γ (n / 2) μ² / k_B = T_N`.
* *Sublattices equal above `T_N`.* `tanh u − tanh v ≤ u − v` for `v ≤ u` (mean value theorem,
  `tanh' = 1 / cosh² ≤ 1`). If `M_A > M_B`, subtracting the equations gives
  `M_A − M_B ≤ (T_N / T)(M_A − M_B) < M_A − M_B`; symmetrically for `M_B > M_A`.
* *Curie–Weiss law.* With `M_A = M_B`, each sublattice satisfies MR-04's Weiss equation for
  `n / 2` moments with constant `−γ`, whose Curie temperature is `−T_N < T`.
  MR-04's `curieWeiss_susceptibility` gives `M_A(0) = 0` and `M_A'(0) = (C / 2) / (T + T_N)`;
  doubling gives `C / (T + T_N)`.
* *Perpendicular response.* For `M_A = (s, p)`, `M_B = (−s, p)` the local field on `A` is
  `(γ s, H − γ p)` and the response is `K · field` for a scalar gain `K`. The `x` component with
  `s ≠ 0` forces `K γ = 1`, and then the `y` component gives `2 p = H / γ`. Conversely, below
  `T_N` take the staggered magnitude `m₀` and `p = H / (2γ)`, `s = √(m₀² − p²)`: the local fields
  are `γ M_A` and `γ M_B`, of length `γ m₀`, and the gain is `m₀ / (γ m₀) = 1 / γ` by the zero-field
  equation. `χ_⊥ = 1 / γ` follows from `p + p = H / γ` near `0`.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open Real Set Filter Topology

/-- Néel temperature `T_N = γ C / 2` of the two-sublattice model. -/
noncomputable def neelTemperature (n μ kB γ : ℝ) : ℝ := γ * curieConstant n μ kB / 2

/-- Collinear Néel equations: `M_A = (n μ / 2) tanh(μ (H − γ M_B) / (k_B T))` and
`M_B = (n μ / 2) tanh(μ (H − γ M_A) / (k_B T))`. -/
def NeelSelfConsistent (n μ kB γ T H MA MB : ℝ) : Prop :=
  MA = n * μ / 2 * tanh (μ * (H - γ * MB) / (kB * T)) ∧
    MB = n * μ / 2 * tanh (μ * (H - γ * MA) / (kB * T))

/-- Planar spin-½ sublattice response to the local field `(hx, hy)`: magnitude
`(n μ / 2) tanh(μ |h| / (k_B T))` along `h / |h|` (and `0` at `h = 0`). -/
noncomputable def sublatticeResponse (n μ kB T hx hy : ℝ) : ℝ × ℝ :=
  (n * μ / 2 * tanh (μ * Real.sqrt (hx ^ 2 + hy ^ 2) / (kB * T)) / Real.sqrt (hx ^ 2 + hy ^ 2) * hx,
    n * μ / 2 * tanh (μ * Real.sqrt (hx ^ 2 + hy ^ 2) / (kB * T)) / Real.sqrt (hx ^ 2 + hy ^ 2) * hy)

/-- Planar Néel equations in the applied field `(Hx, Hy)`:
`M_A = response(H − γ M_B)`, `M_B = response(H − γ M_A)`. -/
def NeelPlanarSelfConsistent (n μ kB γ T Hx Hy MAx MAy MBx MBy : ℝ) : Prop :=
  (MAx, MAy) = sublatticeResponse n μ kB T (Hx - γ * MBx) (Hy - γ * MBy) ∧
    (MBx, MBy) = sublatticeResponse n μ kB T (Hx - γ * MAx) (Hy - γ * MAy)

private theorem neelTemperature_nonneg {n μ kB γ : ℝ} (hn : 0 < n) (hkB : 0 < kB)
    (hγ : 0 < γ) : 0 ≤ neelTemperature n μ kB γ := by
  unfold neelTemperature curieConstant
  positivity

/-- `T_N` is the Weiss Curie temperature of one sublattice (`n / 2` moments, constant `γ`). -/
private theorem weissCurie_half (n μ kB γ : ℝ) :
    weissCurieTemperature (n / 2) μ kB γ = neelTemperature n μ kB γ := by
  unfold weissCurieTemperature neelTemperature curieConstant
  ring

/-- The uniform state `M_A = M_B = M` is MR-04's Weiss equation for `n / 2` moments and
molecular-field constant `−γ`. -/
private theorem neel_uniform_iff {n μ kB γ T H M : ℝ} :
    NeelSelfConsistent n μ kB γ T H M M ↔ WeissSelfConsistent (n / 2) μ kB (-γ) T H M := by
  unfold NeelSelfConsistent WeissSelfConsistent
  have e : n / 2 * μ * tanh (μ * (H + -γ * M) / (kB * T)) =
      n * μ / 2 * tanh (μ * (H - γ * M) / (kB * T)) := by
    rw [show μ * (H + -γ * M) / (kB * T) = μ * (H - γ * M) / (kB * T) by ring]
    ring
  rw [e, and_self]

theorem neel_staggered_iff {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hT : 0 < T) :
    (∃ m, m ≠ 0 ∧ NeelSelfConsistent n μ kB γ T 0 m (-m)) ↔ T < neelTemperature n μ kB γ := by
  have hW := weiss_spontaneous_iff (n := n / 2) (γ := γ) (by positivity) hμ hkB hT
  rw [← weissCurie_half, ← hW]
  apply exists_congr
  intro m
  apply and_congr_right
  intro _
  unfold NeelSelfConsistent WeissSelfConsistent
  rw [show μ * (0 - γ * -m) / (kB * T) = μ * (0 + γ * m) / (kB * T) by ring,
    show μ * (0 - γ * m) / (kB * T) = -(μ * (0 + γ * m) / (kB * T)) by ring, tanh_neg,
    show n * μ / 2 = n / 2 * μ by ring]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, by linear_combination -h⟩

private theorem hasDerivAt_tanh' (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have he : sinh / cosh = tanh := by
    funext y; rw [Pi.div_apply, tanh_eq_sinh_div_cosh]
  rw [he] at h
  convert h using 1
  congr 1
  linear_combination -(cosh_sq x)

/-- `tanh` is `1`-Lipschitz from above: `tanh u − tanh v ≤ u − v` for `v ≤ u`. -/
private theorem tanh_sub_le {u v : ℝ} (huv : v ≤ u) : tanh u - tanh v ≤ u - v := by
  rcases eq_or_lt_of_le huv with h | h
  · subst h; simp
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope tanh (fun y => 1 / cosh y ^ 2) h
    (fun y _ => (hasDerivAt_tanh' y).continuousAt.continuousWithinAt)
    (fun y _ => hasDerivAt_tanh' y)
  have h1 : 1 ≤ cosh c ^ 2 := by nlinarith [one_le_cosh c]
  have h2 : 1 / cosh c ^ 2 ≤ 1 := (div_le_one (by positivity)).2 h1
  have hc' : 1 / cosh c ^ 2 = (tanh u - tanh v) / (u - v) := hc
  rw [hc'] at h2
  exact (div_le_one (sub_pos.2 h)).1 h2

/-- If `M_A > M_B` were a solution above `T_N`, the difference would contract strictly. -/
private theorem not_lt_of_neel {n μ kB γ T H MA MB : ℝ} (hn : 0 < n) (hμ : 0 < μ)
    (hkB : 0 < kB) (hγ : 0 < γ) (hT : 0 < T) (hTN : neelTemperature n μ kB γ < T)
    (hA : MA = n * μ / 2 * tanh (μ * (H - γ * MB) / (kB * T)))
    (hB : MB = n * μ / 2 * tanh (μ * (H - γ * MA) / (kB * T))) : ¬ MB < MA := by
  intro hlt
  have hd : 0 < MA - MB := sub_pos.2 hlt
  have huv : μ * (H - γ * MB) / (kB * T) - μ * (H - γ * MA) / (kB * T) =
      μ * γ * (MA - MB) / (kB * T) := by
    ring
  have hvu : μ * (H - γ * MA) / (kB * T) ≤ μ * (H - γ * MB) / (kB * T) := by
    have : 0 ≤ μ * γ * (MA - MB) / (kB * T) := by positivity
    linarith
  have hkey := tanh_sub_le hvu
  have hc : 0 ≤ n * μ / 2 := by positivity
  have h1 : MA - MB ≤ n * μ / 2 * (μ * γ * (MA - MB) / (kB * T)) := by
    rw [← huv]
    calc MA - MB = n * μ / 2 * (tanh (μ * (H - γ * MB) / (kB * T)) -
          tanh (μ * (H - γ * MA) / (kB * T))) := by linear_combination hA - hB
      _ ≤ n * μ / 2 * (μ * (H - γ * MB) / (kB * T) - μ * (H - γ * MA) / (kB * T)) :=
          mul_le_mul_of_nonneg_left hkey hc
  have h2 : n * μ / 2 * (μ * γ * (MA - MB) / (kB * T)) =
      neelTemperature n μ kB γ * (MA - MB) / T := by
    unfold neelTemperature curieConstant
    ring
  have h3 : neelTemperature n μ kB γ * (MA - MB) < T * (MA - MB) :=
    mul_lt_mul_of_pos_right hTN hd
  have h4 : neelTemperature n μ kB γ * (MA - MB) / T < MA - MB := by
    rw [div_lt_iff₀ hT]; linarith
  linarith

theorem neel_sublattices_eq {n μ kB γ T H MA MB : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hγ : 0 < γ) (hT : 0 < T) (hTN : neelTemperature n μ kB γ < T)
    (hM : NeelSelfConsistent n μ kB γ T H MA MB) : MA = MB := by
  obtain ⟨hA, hB⟩ := hM
  rcases lt_trichotomy MA MB with h | h | h
  · exact absurd h (not_lt_of_neel hn hμ hkB hγ hT hTN hB hA)
  · exact h
  · exact absurd h (not_lt_of_neel hn hμ hkB hγ hT hTN hA hB)

/-- Weiss Curie temperature of one sublattice with constant `−γ`: `−T_N`. -/
private theorem weissCurie_half_neg (n μ kB γ : ℝ) :
    weissCurieTemperature (n / 2) μ kB (-γ) = -neelTemperature n μ kB γ := by
  unfold weissCurieTemperature neelTemperature curieConstant
  ring

theorem neel_exists_uniform_curve {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hγ : 0 < γ) (hT : 0 < T) :
    ∃ M : ℝ → ℝ, ∀ H, NeelSelfConsistent n μ kB γ T H (M H) (M H) := by
  have hTc : weissCurieTemperature (n / 2) μ kB (-γ) ≤ T := by
    rw [weissCurie_half_neg]
    linarith [neelTemperature_nonneg (μ := μ) hn hkB hγ]
  obtain ⟨M, hM⟩ := (weiss_existsUnique_curve (n := n / 2) (γ := -γ) (by positivity) hμ hkB hT
    hTc).exists
  exact ⟨M, fun H => neel_uniform_iff.2 (hM H)⟩

theorem neel_curieWeiss_susceptibility {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ)
    (hkB : 0 < kB) (hγ : 0 < γ) (hT : 0 < T) (hTN : neelTemperature n μ kB γ < T)
    {MA MB : ℝ → ℝ} (hM : ∀ H, NeelSelfConsistent n μ kB γ T H (MA H) (MB H)) :
    MA = MB ∧ MA 0 + MB 0 = 0 ∧
      HasDerivAt (fun H => MA H + MB H)
        (curieConstant n μ kB / (T + neelTemperature n μ kB γ)) 0 := by
  have heq : ∀ H, MA H = MB H := fun H => neel_sublattices_eq hn hμ hkB hγ hT hTN (hM H)
  have hW : ∀ H, WeissSelfConsistent (n / 2) μ kB (-γ) T H (MA H) := by
    intro H
    have h := hM H
    rw [← heq H] at h
    exact neel_uniform_iff.1 h
  have hTc : weissCurieTemperature (n / 2) μ kB (-γ) < T := by
    rw [weissCurie_half_neg]
    linarith [neelTemperature_nonneg (μ := μ) hn hkB hγ]
  have hc := curieWeiss_susceptibility (n := n / 2) (γ := -γ) (by positivity) hμ hkB hT hTc hW
  have hf : (fun H => MA H + MB H) = fun H => MA H + MA H := by
    funext H; rw [heq H]
  refine ⟨funext heq, ?_, ?_⟩
  · rw [← heq 0, hc.1, add_zero]
  · rw [hf]
    convert hc.2.add hc.2 using 1
    rw [weissCurie_half_neg, sub_neg_eq_add]
    unfold curieConstant
    ring

/-- The `x` component of a canted `A` equation forces gain `K = 1 / γ`; then the `y` component
gives `2 p = H / γ`. -/
private theorem canted_algebra {K s p H γ : ℝ} (hs : s ≠ 0) (hγ : γ ≠ 0)
    (h1 : s = K * (0 - γ * -s)) (h2 : p = K * (H - γ * p)) : p + p = H / γ := by
  have hK : K * γ = 1 := by
    have h : s * (K * γ - 1) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hs
    · linarith
  rw [eq_div_iff hγ]
  linear_combination γ * h2 - (γ * p - H) * hK

theorem neel_perp_canted {n μ kB γ T H s p : ℝ} (hγ : γ ≠ 0) (hs : s ≠ 0)
    (hM : NeelPlanarSelfConsistent n μ kB γ T 0 H s p (-s) p) : p + p = H / γ := by
  obtain ⟨hA, -⟩ := hM
  unfold sublatticeResponse at hA
  rw [Prod.mk.injEq] at hA
  exact canted_algebra hs hγ hA.1 hA.2

/-- A local field `γ (x, y)` with `|(x, y)| = m₀` reproduces `(x, y)` when `m₀` solves the
zero-field staggered equation. -/
private theorem response_parallel {n μ kB γ T m₀ x y : ℝ} (hγ : 0 < γ) (hm₀ : 0 < m₀)
    (hfix : m₀ = n * μ / 2 * tanh (μ * γ * m₀ / (kB * T))) (hxy : x ^ 2 + y ^ 2 = m₀ ^ 2) :
    sublatticeResponse n μ kB T (γ * x) (γ * y) = (x, y) := by
  have hγ' : γ ≠ 0 := hγ.ne'
  have hm₀' : m₀ ≠ 0 := hm₀.ne'
  have hr : (γ * x) ^ 2 + (γ * y) ^ 2 = (γ * m₀) ^ 2 := by linear_combination γ ^ 2 * hxy
  have ht : n * μ / 2 * tanh (μ * (γ * m₀) / (kB * T)) = m₀ := by
    rw [show μ * (γ * m₀) = μ * γ * m₀ by ring]
    exact hfix.symm
  unfold sublatticeResponse
  rw [hr, Real.sqrt_sq (by positivity), ht, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

theorem neel_perp_exists {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hγ : 0 < γ) (hT : 0 < T) (hTN : T < neelTemperature n μ kB γ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ = n * μ / 2 * tanh (μ * γ * m₀ / (kB * T)) ∧
      ∀ H : ℝ, |H| < 2 * γ * m₀ →
        ∃ s : ℝ, s ≠ 0 ∧ s ^ 2 + (H / (2 * γ)) ^ 2 = m₀ ^ 2 ∧
          NeelPlanarSelfConsistent n μ kB γ T 0 H s (H / (2 * γ)) (-s) (H / (2 * γ)) := by
  have hγ' : γ ≠ 0 := hγ.ne'
  obtain ⟨m, hm0, hm⟩ := (neel_staggered_iff (γ := γ) hn hμ hkB hT).2 hTN
  have hm1 : m = n * μ / 2 * tanh (μ * γ * m / (kB * T)) := by
    have h := hm.1
    rwa [show μ * (0 - γ * -m) / (kB * T) = μ * γ * m / (kB * T) by ring] at h
  have hm2 : |m| = n * μ / 2 * tanh (μ * γ * |m| / (kB * T)) := by
    rcases le_or_gt 0 m with h | h
    · rw [abs_of_nonneg h]; exact hm1
    · rw [abs_of_neg h, show μ * γ * -m / (kB * T) = -(μ * γ * m / (kB * T)) by ring, tanh_neg]
      linear_combination -hm1
  obtain ⟨m₀, hm₀, hfix⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ = n * μ / 2 * tanh (μ * γ * m₀ / (kB * T)) :=
    ⟨|m|, abs_pos.2 hm0, hm2⟩
  refine ⟨m₀, hm₀, hfix, fun H hH => ?_⟩
  have hpabs : |H / (2 * γ)| < m₀ := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * γ), div_lt_iff₀ (by positivity)]
    calc |H| < 2 * γ * m₀ := hH
      _ = m₀ * (2 * γ) := by ring
  have hp : (H / (2 * γ)) ^ 2 < m₀ ^ 2 := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hpabs
    nlinarith [mul_pos (sub_pos.2 h2) (by linarith : (0 : ℝ) < m₀ + H / (2 * γ))]
  have hsq : 0 ≤ m₀ ^ 2 - (H / (2 * γ)) ^ 2 := by linarith
  refine ⟨Real.sqrt (m₀ ^ 2 - (H / (2 * γ)) ^ 2),
    (Real.sqrt_pos.2 (by linarith)).ne', ?_, ?_⟩
  · rw [Real.sq_sqrt hsq]; ring
  have hxyA : (Real.sqrt (m₀ ^ 2 - (H / (2 * γ)) ^ 2)) ^ 2 + (H / (2 * γ)) ^ 2 = m₀ ^ 2 := by
    rw [Real.sq_sqrt hsq]; ring
  have hxyB : (-Real.sqrt (m₀ ^ 2 - (H / (2 * γ)) ^ 2)) ^ 2 + (H / (2 * γ)) ^ 2 = m₀ ^ 2 := by
    rw [neg_sq]; exact hxyA
  unfold NeelPlanarSelfConsistent
  rw [show (0 : ℝ) - γ * -Real.sqrt (m₀ ^ 2 - (H / (2 * γ)) ^ 2) =
      γ * Real.sqrt (m₀ ^ 2 - (H / (2 * γ)) ^ 2) by ring,
    show (0 : ℝ) - γ * Real.sqrt (m₀ ^ 2 - (H / (2 * γ)) ^ 2) =
      γ * -Real.sqrt (m₀ ^ 2 - (H / (2 * γ)) ^ 2) by ring,
    show H - γ * (H / (2 * γ)) = γ * (H / (2 * γ)) by field_simp <;> ring]
  exact ⟨(response_parallel hγ hm₀ hfix hxyA).symm, (response_parallel hγ hm₀ hfix hxyB).symm⟩

theorem neel_perp_susceptibility {n μ kB γ T : ℝ} (hγ : 0 < γ) {s p : ℝ → ℝ}
    (hloc : ∀ᶠ H in 𝓝 (0 : ℝ),
      s H ≠ 0 ∧ NeelPlanarSelfConsistent n μ kB γ T 0 H (s H) (p H) (-s H) (p H)) :
    HasDerivAt (fun H => p H + p H) (1 / γ) 0 := by
  have hlin : HasDerivAt (fun H : ℝ => H / γ) (1 / γ) 0 := (hasDerivAt_id' (0 : ℝ)).div_const γ
  refine hlin.congr_of_eventuallyEq ?_
  exact hloc.mono fun H hH => neel_perp_canted hγ.ne' hH.1 hH.2

end Coelestis.MaterialsResponse
