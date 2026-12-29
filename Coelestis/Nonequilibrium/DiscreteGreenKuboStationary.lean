import Coelestis.Nonequilibrium.DiscreteGreenKuboLimit
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Nat.Dist

/-!
# Discrete Einstein–Green–Kubo limit from stationary velocities (NE-31)

Theory: sample velocities `v₀, v₁, …` of a tagged particle with time step `dt`, so that the
displacement after `n` steps is `x_n − x_0 = dt Σ_{i<n} v_i`. If the velocity process is
wide-sense stationary, `E⟨v_i, v_{i+k}⟩ = C_k` for all `i, k`, then the mean-square displacement
is the triangular lag sum `MSD_n = dt² (n C₀ + 2 Σ_{k=1}^{n−1} (n − k) C_k)`, and for an absolutely
summable VACF `MSD_n/(6 dt n)` tends to the discrete Green–Kubo sum (NE-31.1).

Setting and assumptions: a measure space `(Ω, P)`, velocities `v i : Ω → E` in a real inner-product
space with finite second moments (`hL2`), wide-sense stationarity (`hStat`), positive time step
(`hdt`) and absolute summability of the VACF (`hSummable`). The factor `6 = 2d` is the
three-dimensional Einstein normalization inherited from NE-31.1; the identities hold for any `E`.
Version: discrete time, ensemble averages.
Proof sketch: `‖Σ v_i‖² = Σ_{i,j} ⟨v_i, v_j⟩`; integrate term by term (each `⟨v_i, v_j⟩` is
integrable by Cauchy–Schwarz in `L²`); stationarity and symmetry give `C_{|i−j|}`; the double sum
over `|i − j|` is the triangular sum by induction on `n`; then apply NE-31.1.
Not covered: continuous-time sampling, statistical convergence of trajectory estimators,
non-summable correlations (counterexample in NE-31: `C_k = 1`).
Catalogue id: NE-31 (proposed NE-31.2–NE-31.4). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

open Filter Finset MeasureTheory
open scoped Topology

/-- The lag double sum: `Σ_{i,j<n} C_{|i−j|} = n C₀ + 2 Σ_{k=1}^{n−1} (n − k) C_k`. -/
theorem lag_double_sum (C : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, C (Nat.dist i j)
      = (n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hReflect : ∑ i ∈ range n, C (Nat.dist i n) = ∑ k ∈ Ico 1 (n + 1), C k := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      congr 1
      unfold Nat.dist
      omega
    have hSplit : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), C (Nat.dist i j)
        = ∑ i ∈ range n, ∑ j ∈ range n, C (Nat.dist i j)
          + 2 * ∑ i ∈ range n, C (Nat.dist i n) + C 0 := by
      simp only [sum_range_succ, sum_add_distrib, Nat.dist_self]
      have hSym : ∑ j ∈ range n, C (Nat.dist n j) = ∑ i ∈ range n, C (Nat.dist i n) :=
        sum_congr rfl fun j _ => by rw [Nat.dist_comm]
      rw [hSym]
      ring
    have hTop : ∑ k ∈ Ico 1 (n + 1), ((n : ℝ) - k) * C k
        = ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp
      · rw [sum_Ico_succ_top (by omega : 1 ≤ n)]
        simp
    have hWeights : ∑ k ∈ Ico 1 (n + 1), (((n + 1 : ℕ) : ℝ) - k) * C k
        = ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k + ∑ k ∈ Ico 1 (n + 1), C k := by
      rw [← hTop, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [hSplit, ih, hReflect, hWeights]
    push_cast
    ring

/-- Wide-sense stationarity gives the lag correlation for any ordered pair:
`E⟨v_i, v_j⟩ = C_{|i−j|}`. -/
theorem stationary_inner_dist {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ℕ → Ω → E) (C : ℕ → ℝ)
    (hStat : ∀ i k : ℕ, ∫ ω, inner ℝ (v i ω) (v (i + k) ω) ∂P = C k) (i j : ℕ) :
    ∫ ω, inner ℝ (v i ω) (v j ω) ∂P = C (Nat.dist i j) := by
  rcases le_total i j with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [hStat i k]
    congr 1
    unfold Nat.dist
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hComm : (fun ω => inner ℝ (v (j + k) ω) (v j ω))
        = fun ω => inner ℝ (v j ω) (v (j + k) ω) :=
      funext fun ω => real_inner_comm _ _
    rw [hComm, hStat j k]
    congr 1
    unfold Nat.dist
    omega

/-- **Triangular MSD identity from stationarity.** For wide-sense stationary velocities with
finite second moments, the ensemble mean-square displacement after `n` steps is
`dt² (n C₀ + 2 Σ_{k=1}^{n−1} (n − k) C_k)`. -/
theorem stationary_msd_triangular {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ℕ → Ω → E) (C : ℕ → ℝ) (dt : ℝ)
    (hL2 : ∀ i, MemLp (v i) 2 P)
    (hStat : ∀ i k : ℕ, ∫ ω, inner ℝ (v i ω) (v (i + k) ω) ∂P = C k) (n : ℕ) :
    ∫ ω, ‖dt • ∑ i ∈ range n, v i ω‖ ^ 2 ∂P
      = dt ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k) := by
  have hInt : ∀ i j, Integrable (fun ω => inner ℝ (v i ω) (v j ω)) P := by
    intro i j
    refine (L2.integrable_inner (𝕜 := ℝ) ((hL2 i).toLp (v i)) ((hL2 j).toLp (v j))).congr ?_
    filter_upwards [(hL2 i).coeFn_toLp, (hL2 j).coeFn_toLp] with ω hi hj
    rw [hi, hj]
  have hPoint : ∀ ω, ‖dt • ∑ i ∈ range n, v i ω‖ ^ 2
      = dt ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, inner ℝ (v i ω) (v j ω) := by
    intro ω
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
  have hRow : ∀ i, ∫ ω, ∑ j ∈ range n, inner ℝ (v i ω) (v j ω) ∂P
      = ∑ j ∈ range n, C (Nat.dist i j) := fun i => by
    rw [integral_finsetSum _ (fun j _ => hInt i j)]
    exact sum_congr rfl fun j _ => stationary_inner_dist v C hStat i j
  simp_rw [hPoint]
  rw [integral_const_mul,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt i j))]
  simp_rw [hRow]
  rw [lag_double_sum]

/-- **Discrete Einstein–Green–Kubo limit for stationary velocities.** The triangular identity
assumed in NE-31.1 is derived from wide-sense stationarity, so the long-time Einstein ratio of the
mean-square displacement tends to the discrete Green–Kubo sum. -/
theorem discrete_green_kubo_of_stationary {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ℕ → Ω → E) (C : ℕ → ℝ) {dt : ℝ}
    (hdt : 0 < dt) (hL2 : ∀ i, MemLp (v i) 2 P)
    (hStat : ∀ i k : ℕ, ∫ ω, inner ℝ (v i ω) (v (i + k) ω) ∂P = C k)
    (hSummable : Summable (fun k => ‖C k‖)) :
    Tendsto (fun n : ℕ => (∫ ω, ‖dt • ∑ i ∈ range n, v i ω‖ ^ 2 ∂P) / (6 * dt * n)) atTop
      (𝓝 (dt / 6 * (C 0 + 2 * ∑' k, if 1 ≤ k then C k else 0))) :=
  discrete_green_kubo_einstein_limit (fun n => ∫ ω, ‖dt • ∑ i ∈ range n, v i ω‖ ^ 2 ∂P) C hdt
    hSummable (stationary_msd_triangular v C dt hL2 hStat)

end Coelestis.Nonequilibrium
