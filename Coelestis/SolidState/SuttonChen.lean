import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SS-27 · Equilibrium dilation of a fixed Sutton–Chen shell

A nonempty finite index type represents the fixed neighbors of one site. Their radii are
positive, as are the energy scale `ε`, length scale `a` and embedding coefficient `c`.
The real exponents satisfy `n > m > 0`. The pair contribution includes the per-site factor
`1/2`. Factoring out the uniform dilation gives a difference of two powers with positive
coefficients. The derivative changes sign exactly once, giving a strict global minimum
among positive dilations. The shell membership is fixed throughout.
-/

set_option autoImplicit false

open scoped BigOperators
open Set

namespace Coelestis.SolidState

/-- Inverse-power sum over the fixed shell after dilation by `s`. -/
noncomputable def suttonChenShellSum {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (a p s : ℝ) : ℝ :=
  ∑ i, (a / (s * r i)) ^ p

/-- Per-site Sutton–Chen energy, with half the pair sum and the square-root embedding term. -/
noncomputable def suttonChenEnergy {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (ε a c n m s : ℝ) : ℝ :=
  ε / 2 * suttonChenShellSum r a n s - ε * c * Real.sqrt (suttonChenShellSum r a m s)

/-- Coefficient of the repulsive power in the reduced energy. -/
noncomputable def suttonChenPairCoeff {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (ε a n : ℝ) : ℝ :=
  ε / 2 * suttonChenShellSum r a n 1

/-- Coefficient of the attractive power in the reduced energy. -/
noncomputable def suttonChenEmbeddingCoeff {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (ε a c m : ℝ) : ℝ :=
  ε * c * Real.sqrt (suttonChenShellSum r a m 1)

private theorem suttonChenShellSum_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {a s : ℝ} (hr : ∀ i, 0 < r i) (ha : 0 < a) (hs : 0 < s) (p : ℝ) :
    0 < suttonChenShellSum r a p s := by
  unfold suttonChenShellSum
  exact Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (div_pos ha (mul_pos hs (hr i))) p)
    Finset.univ_nonempty

private theorem suttonChenShellSum_dilation {ι : Type*} [Fintype ι]
    {r : ι → ℝ} {a s : ℝ} (hr : ∀ i, 0 < r i) (ha : 0 < a) (hs : 0 < s) (p : ℝ) :
    suttonChenShellSum r a p s = s ^ (-p) * suttonChenShellSum r a p 1 := by
  simp only [suttonChenShellSum, one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show a / (s * r i) = s⁻¹ * (a / r i) by
    rw [div_mul_eq_div_div_swap, div_eq_mul_inv (a / r i) s, mul_comm],
    Real.mul_rpow (inv_nonneg.mpr hs.le) (div_nonneg ha.le (hr i).le),
    ← Real.rpow_neg_eq_inv_rpow]

/-- A positive dilation pulls one power from each shell sum and half a power from its square root. -/
theorem suttonChen_energy_dilation {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {ε a c n m s : ℝ} (hr : ∀ i, 0 < r i)
    (hε : 0 < ε) (ha : 0 < a) (hc : 0 < c) (hs : 0 < s) :
    0 < suttonChenPairCoeff r ε a n ∧
    0 < suttonChenEmbeddingCoeff r ε a c m ∧
    suttonChenEnergy r ε a c n m s =
      suttonChenPairCoeff r ε a n * s ^ (-n) -
        suttonChenEmbeddingCoeff r ε a c m * s ^ (-(m / 2)) := by
  have hPairSum := suttonChenShellSum_pos hr ha (by norm_num : (0 : ℝ) < 1) n
  have hDensitySum := suttonChenShellSum_pos hr ha (by norm_num : (0 : ℝ) < 1) m
  refine ⟨mul_pos (half_pos hε) hPairSum, mul_pos (mul_pos hε hc) (Real.sqrt_pos.2 hDensitySum), ?_⟩
  have hSqrt : Real.sqrt (s ^ (-m)) = s ^ (-(m / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
    congr 1
    ring
  unfold suttonChenEnergy suttonChenPairCoeff suttonChenEmbeddingCoeff
  rw [suttonChenShellSum_dilation hr ha hs n, suttonChenShellSum_dilation hr ha hs m,
    Real.sqrt_mul (Real.rpow_nonneg hs.le _), hSqrt]
  ring

/-- The unique positive equilibrium dilation obeys the power identity and minimizes the energy
strictly over all other positive dilations. -/
theorem suttonChen_equilibrium_dilation {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {ε a c n m : ℝ} (hr : ∀ i, 0 < r i)
    (hε : 0 < ε) (ha : 0 < a) (hc : 0 < c) (hm : 0 < m) (hmn : m < n) :
    ∃! s₀ : ℝ, 0 < s₀ ∧
      s₀ ^ (n - m / 2) =
        2 * n * suttonChenPairCoeff r ε a n / (m * suttonChenEmbeddingCoeff r ε a c m) ∧
      ∀ s : ℝ, 0 < s → s ≠ s₀ →
        suttonChenEnergy r ε a c n m s₀ < suttonChenEnergy r ε a c n m s := by
  let A := suttonChenPairCoeff r ε a n
  let B := suttonChenEmbeddingCoeff r ε a c m
  let f : ℝ → ℝ := fun x => A * x ^ (-n) - B * x ^ (-(m / 2))
  let d : ℝ := n - m / 2
  let K : ℝ := 2 * n * A / (m * B)
  let s₀ : ℝ := K ^ d⁻¹
  have hCoeffs :=
    suttonChen_energy_dilation (n := n) (m := m) hr hε ha hc (by norm_num : (0 : ℝ) < 1)
  have hA : 0 < A := hCoeffs.1
  have hB : 0 < B := hCoeffs.2.1
  have hScale (x : ℝ) (hx : 0 < x) : suttonChenEnergy r ε a c n m x = f x :=
    (suttonChen_energy_dilation hr hε ha hc hx).2.2
  have hn : 0 < n := hm.trans hmn
  have hd : 0 < d := by
    dsimp [d]
    linarith
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos hK _
  have hRoot : s₀ ^ d = K := Real.rpow_inv_rpow hK.le hd.ne'
  have hDen : 0 < m * B := mul_pos hm hB
  have hBalance : (m / 2) * B * K = n * A := by
    have hCleared : K * (m * B) = 2 * n * A :=
      (eq_div_iff hDen.ne').mp (rfl : K = 2 * n * A / (m * B))
    calc
      (m / 2) * B * K = K * (m * B) / 2 := by ring
      _ = n * A := by rw [hCleared]; ring
  have hDeriv (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (x ^ (-n - 1) * ((m / 2) * B * x ^ d - n * A)) x := by
    have hRep := Real.hasDerivAt_rpow_const (p := -n) (Or.inl hx.ne')
    have hAttr := Real.hasDerivAt_rpow_const (p := -(m / 2)) (Or.inl hx.ne')
    have hPower : x ^ (-(m / 2) - 1) = x ^ (-n - 1) * x ^ d := by
      rw [← Real.rpow_add hx]
      congr 1
      dsimp [d]
      ring
    convert (hRep.const_mul A).sub (hAttr.const_mul B) using 1
    rw [hPower]
    ring
  have hAnti : StrictAntiOn f (Ioc 0 s₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    · intro x hx
      exact (hDeriv x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hDeriv x hx.1).deriv]
      have hLt : x ^ d < K := (Real.rpow_lt_rpow hx.1.le hx.2 hd).trans_eq hRoot
      have hWeighted := mul_lt_mul_of_pos_left hLt (mul_pos (half_pos hm) hB)
      exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx.1 _) (sub_neg.mpr (hWeighted.trans_eq hBalance))
  have hMono : StrictMonoOn f (Ici s₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro x hx
      exact (hDeriv x (hs₀.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hAbove : s₀ < x := hx
      have hxPos := hs₀.trans hAbove
      rw [(hDeriv x hxPos).deriv]
      have hGt : K < x ^ d := hRoot.symm.trans_lt (Real.rpow_lt_rpow hs₀.le hAbove hd)
      have hWeighted := mul_lt_mul_of_pos_left hGt (mul_pos (half_pos hm) hB)
      exact mul_pos (Real.rpow_pos_of_pos hxPos _) (sub_pos.mpr (hBalance.symm.trans_lt hWeighted))
  refine ⟨s₀, ⟨hs₀, hRoot, ?_⟩, ?_⟩
  · intro s hs hne
    rw [hScale s₀ hs₀, hScale s hs]
    rcases lt_or_gt_of_ne hne with hBelow | hAbove
    · exact hAnti ⟨hs, hBelow.le⟩ ⟨hs₀, le_rfl⟩ hBelow
    · exact hMono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hAbove.le) hAbove
  · intro s hs
    rcases hs with ⟨hsPos, hsRoot, _⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hBelow | hAbove
    · exact (Real.rpow_lt_rpow hsPos.le hBelow hd).ne (hsRoot.trans hRoot.symm)
    · exact (Real.rpow_lt_rpow hs₀.le hAbove hd).ne (hRoot.trans hsRoot.symm)

end Coelestis.SolidState
