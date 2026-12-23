import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Asymptotics.Lemmas
import CoelestisShared.RealElementary

/-!
# CE-29 · Lumped-capacitance approximation: an `O(Bi)` sup-norm bound (finite-volume slab)

**Theory.** A body with uniform initial excess temperature `θ₀` cools by convection into an
ambient fluid. When the Biot number `Bi = h L / k` is small, conduction inside the body is fast
compared with the surface exchange and the temperature stays nearly uniform, so it follows the
lumped (Newton-cooling) solution `θ₀ e^{−λ t}` with `λ = h A / (ρ c_p V) = h / (ρ c_p L)`
(equivalently `λ t = Bi · Fo`). This file proves the quantitative statement: the absolute error
is `O(Bi)` in the sup norm, uniformly in position and in all times `t ≥ 0`.

**Setting (finite-volume half slab).** Half of a symmetric slab of half-thickness `L` is divided
into `N` equal cells; cell `0` touches the insulated mid-plane and cell `N − 1` the cooled
surface. With cell width `Δx = L / N`, the data are the cell heat capacity per unit area
`c = ρ c_p Δx`, the conductance between neighbouring cells `K = k / Δx` and the surface
heat-transfer coefficient `h`. The excess temperatures `θ i t` (ambient = 0) obey

  `c θᵢ' = netFlux N K h θ i`,  where for cell `i`
  `netFlux = K (θ_{i−1} − θᵢ) [i > 0] + (K (θ_{i+1} − θᵢ) if i + 1 < N, else −h θᵢ)`,

with `θᵢ(0) = θ₀`. In these variables `Bi = h N / K` (`biotNumber`, equal to `h L / k`) and the
lumped rate is `λ = h / (N c)` (`lumpedRate`, total surface conductance over total capacity).

**Assumptions (explicit hypotheses).** `0 < c`, `0 < K`, `0 ≤ h`; each `θ i` is continuous on
`[0, ∞)`, differentiable for `t > 0` and satisfies the cell balance there; the initial state is
uniform. Existence of the solution is assumed, not proved (the hypotheses are a linear ODE system
and the test file exhibits a solution).

**Main results.**
* `nonneg_of_supersolution`: discrete comparison principle. If `c w' ≥ netFlux w` for `t > 0`
  and `w ≥ 0` at `t = 0`, then `w ≥ 0` for all `t ≥ 0`.
* `lumped_capacitance_sup_bound`: for every cell `i` and every `t ≥ 0`,
  `|θᵢ(t) − θ₀ e^{−λ t}| ≤ (3/2) · Bi · |θ₀|`.
  The constant `3/2` is independent of `N`, of `t` and of `Bi` (the bound holds for all `Bi ≥ 0`;
  it is informative for `Bi < 1`).

**Version.** Finite-volume (method-of-lines) slab, symmetric about the mid-plane, uniform initial
temperature, absolute error in the sup norm uniformly for `t ≥ 0`. This is the owner-selected
reading (gap decision, row 21, option A).

**Proof sketch.** Comparison with parabolic barriers. The energy `∑ (min wᵢ 0)²` of the negative
part of a supersolution satisfies `E' ≤ (2 K N / c) E` and `E(0) = 0`, hence `E ≡ 0`. Upper
barrier: `A e^{−μ t} (1 − β (2i+1)²)` with `μ = λ / (1 + Bi)`, `8 K β = c μ`,
`A = 1 + Bi / (2 + Bi)`. Lower barrier: `e^{−λ t} (1 − γ (2i+1)²)` with
`γ = h / (8 K N + h (2N − 1)²)`. Then `A e^{−μ t} − e^{−λ t} ≤ Bi/2 + Bi` because
`e^{−s} − e^{−(1+Bi)s} ≤ Bi · s e^{−s} ≤ Bi`, and `1 − γ (2i+1)² ≥ 1 − Bi/2`.

**Not covered.** The continuum slab (heat equation with Robin boundary condition; it needs a PDE
comparison principle or a Robin eigenfunction expansion) and the limit `N → ∞`; cylinders,
spheres and general bodies; non-uniform initial temperature or time-dependent ambient
temperature; the relative error `θ / θ_lump`, which is not uniform in time; existence and
uniqueness of the solution; sharp constants.

Catalogue id: not yet assigned (lumped capacitance, gap row 21).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Asymptotics Filter Topology

namespace Coelestis.ChemicalEngineering

/-- Net heat flow (per unit area) into cell `i` of an `N`-cell chain: conductance `K` to each
existing neighbour, and conductance `h` from the last cell (`i + 1 = N`) to the ambient, whose
excess temperature is `0`. Cell `0` has no left neighbour (insulated mid-plane). -/
noncomputable def netFlux (N : ℕ) (K h : ℝ) (θ : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if 0 < i then K * (θ (i - 1) - θ i) else 0) +
    (if i + 1 < N then K * (θ (i + 1) - θ i) else -(h * θ i))

/-- Biot number `Bi = h N / K` of the `N`-cell slab; with `K = k / Δx` and `N Δx = L` it is
`h L / k`. -/
noncomputable def biotNumber (N : ℕ) (K h : ℝ) : ℝ := h * N / K

/-- Lumped cooling rate `λ = h / (N c)`: surface conductance over total heat capacity. -/
noncomputable def lumpedRate (N : ℕ) (c h : ℝ) : ℝ := h / (N * c)

/-! ### Algebra of the cell balance -/

/-- Parabolic cell profile `1 − β (2j+1)²` (cell centres at `(j + 1/2) Δx`). -/
private def quadProfile (β : ℝ) (j : ℕ) : ℝ := 1 - β * (2 * (j : ℝ) + 1) ^ 2

private lemma netFlux_smul_sub {N : ℕ} {K h : ℝ} (s : ℝ) (P θ : ℕ → ℝ) (i : ℕ) :
    netFlux N K h (fun j => s * P j - θ j) i = s * netFlux N K h P i - netFlux N K h θ i := by
  simp only [netFlux]
  split_ifs <;> ring

private lemma netFlux_sub_smul {N : ℕ} {K h : ℝ} (s : ℝ) (θ P : ℕ → ℝ) (i : ℕ) :
    netFlux N K h (fun j => θ j - s * P j) i = netFlux N K h θ i - s * netFlux N K h P i := by
  simp only [netFlux]
  split_ifs <;> ring

private lemma netFlux_neg {N : ℕ} {K h : ℝ} (θ : ℕ → ℝ) (i : ℕ) :
    netFlux N K h (fun j => -θ j) i = -netFlux N K h θ i := by
  simp only [netFlux]
  split_ifs <;> ring

private lemma netFlux_quadProfile {N : ℕ} {K h : ℝ} (β : ℝ) (i : ℕ) :
    netFlux N K h (quadProfile β) i =
      if i + 1 < N then -(8 * K * β) else 8 * K * β * i - h * quadProfile β i := by
  simp only [netFlux, quadProfile]
  split_ifs
  all_goals first
    | (have hc : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := (by rw [Nat.cast_sub (by omega), Nat.cast_one])
       rw [hc]; (try push_cast); ring)
    | (obtain rfl : i = 0 := by omega
       (try push_cast); ring)

/-- The upper parabolic profile is a supersolution profile of decay rate `8 K β / c`. -/
private lemma upper_profile {N : ℕ} {K h β : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (hβ0 : 0 ≤ β)
    (hβ : β * (8 * (N : ℝ) * (K + h * N)) = h) {i : ℕ} (hi : i < N) :
    netFlux N K h (quadProfile β) i ≤ -(8 * K * β) * quadProfile β i := by
  rw [netFlux_quadProfile]
  simp only [quadProfile]
  split_ifs with hlt
  · have : 0 ≤ K * β * (β * (2 * (i : ℝ) + 1) ^ 2) :=
      mul_nonneg (mul_nonneg hK hβ0) (mul_nonneg hβ0 (sq_nonneg _))
    linarith
  · obtain rfl : N = i + 1 := by omega
    push_cast at hβ
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hsq : β * (2 * (i : ℝ) + 1) ^ 2 ≤ 4 * β * ((i : ℝ) + 1) ^ 2 := by
      have : 0 ≤ β * (4 * (i : ℝ) + 3) := mul_nonneg hβ0 (by linarith)
      linarith
    have hA : 0 ≤ K * i + h * ((i : ℝ) + 1) ^ 2 :=
      add_nonneg (mul_nonneg hK hi0) (mul_nonneg hh (sq_nonneg _))
    have h1 : β * (2 * (i : ℝ) + 1) ^ 2 * (K * i + h * ((i : ℝ) + 1) ^ 2) ≤
        4 * β * ((i : ℝ) + 1) ^ 2 * (K * i + h * ((i : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_right hsq hA
    have h2 : 4 * β * ((i : ℝ) + 1) ^ 2 * (K * i + h * ((i : ℝ) + 1) ^ 2) ≤
        4 * β * ((i : ℝ) + 1) ^ 2 * (2 * ((i : ℝ) + 1) * (K + h * ((i : ℝ) + 1))) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) hβ0) (sq_nonneg _))
      have := mul_nonneg hK (by linarith : (0 : ℝ) ≤ i + 2)
      have := mul_nonneg hh (sq_nonneg ((i : ℝ) + 1))
      nlinarith
    have h3 : 4 * β * ((i : ℝ) + 1) ^ 2 * (2 * ((i : ℝ) + 1) * (K + h * ((i : ℝ) + 1))) =
        ((i : ℝ) + 1) ^ 2 * h := by
      linear_combination ((i : ℝ) + 1) ^ 2 * hβ
    have key : 0 ≤ β * (h * ((i : ℝ) + 1) ^ 2 -
        β * (2 * (i : ℝ) + 1) ^ 2 * (K * i + h * ((i : ℝ) + 1) ^ 2)) :=
      mul_nonneg hβ0 (by linarith)
    have e : -(8 * K * β) * (1 - β * (2 * (i : ℝ) + 1) ^ 2) -
        (8 * K * β * i - h * (1 - β * (2 * (i : ℝ) + 1) ^ 2)) =
        8 * (β * (h * ((i : ℝ) + 1) ^ 2 -
          β * (2 * (i : ℝ) + 1) ^ 2 * (K * i + h * ((i : ℝ) + 1) ^ 2))) := by
      linear_combination (β * (2 * (i : ℝ) + 1) ^ 2 - 1) * hβ
    linarith

/-- The lower parabolic profile is a subsolution profile of decay rate `h / (N c)`, written
multiplied by `N`. -/
private lemma lower_profile {N : ℕ} {K h γ : ℝ} (hh : 0 ≤ h) (hγ0 : 0 ≤ γ)
    (hγ : γ * (8 * K * N + h * (2 * (N : ℝ) - 1) ^ 2) = h) {i : ℕ} (hi : i < N) :
    -h * quadProfile γ i ≤ (N : ℝ) * netFlux N K h (quadProfile γ) i := by
  rw [netFlux_quadProfile]
  simp only [quadProfile]
  split_ifs with hlt
  · have hi' : i + 1 ≤ N := hi
    have hi1 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi'
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hsq : (2 * (i : ℝ) + 1) ^ 2 ≤ (2 * (N : ℝ) - 1) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * N - 1 - (2 * i + 1))
        (by linarith : (0 : ℝ) ≤ 2 * N - 1 + (2 * i + 1))]
    have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hγ0 hh)
    linarith
  · obtain rfl : N = i + 1 := by omega
    push_cast at hγ ⊢
    refine le_of_eq ?_
    linear_combination (-(i : ℝ)) * hγ

/-! ### Exponential estimate -/

private lemma exp_gap {μ B t A : ℝ} (hμ : 0 ≤ μ) (hB : 0 ≤ B) (ht : 0 ≤ t) (hA1 : 1 ≤ A)
    (hA2 : A ≤ 1 + B / 2) :
    A * Real.exp (-μ * t) - Real.exp (-(μ * (1 + B)) * t) ≤ 3 / 2 * B := by
  have hs : 0 ≤ μ * t := mul_nonneg hμ ht
  have e1 : Real.exp (-(μ * (1 + B)) * t) = Real.exp (-μ * t) * Real.exp (-(μ * t * B)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos := Real.exp_pos (-μ * t)
  have hmul : Real.exp (μ * t) * Real.exp (-μ * t) = 1 := by
    rw [← Real.exp_add, show μ * t + -μ * t = 0 by ring, Real.exp_zero]
  have e2 : μ * t * Real.exp (-μ * t) ≤ 1 := by
    have h1 := Real.add_one_le_exp (μ * t)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : μ * t ≤ Real.exp (μ * t)) hpos.le
    linarith
  have e3 : 1 - Real.exp (-(μ * t * B)) ≤ μ * t * B := by
    have := Real.add_one_le_exp (-(μ * t * B))
    linarith
  have e4 : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 : (A - 1) * Real.exp (-μ * t) ≤ A - 1 := mul_le_of_le_one_right (by linarith) e4
  have h2 : Real.exp (-μ * t) * (1 - Real.exp (-(μ * t * B))) ≤
      Real.exp (-μ * t) * (μ * t * B) := mul_le_mul_of_nonneg_left e3 hpos.le
  have h3 : μ * t * Real.exp (-μ * t) * B ≤ 1 * B := mul_le_mul_of_nonneg_right e2 hB
  rw [e1]
  linarith

/-! ### Comparison principle -/

private lemma negPart_mul_sub_le (a b : ℝ) : min a 0 * (b - a) ≤ (min b 0) ^ 2 / 2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
    nlinarith [sq_nonneg (b - a), sq_nonneg a]
  · rw [min_eq_left ha, min_eq_right hb]
    nlinarith [mul_nonneg (neg_nonneg.mpr ha) hb, sq_nonneg a]
  · rw [min_eq_right ha]
    nlinarith [sq_nonneg (min b 0)]
  · rw [min_eq_right ha]
    nlinarith [sq_nonneg (min b 0)]

/-- The negative part of a cell temperature times the net flux is controlled by the total
negative-part energy. -/
private lemma negPart_mul_netFlux_le {N : ℕ} {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (v : ℕ → ℝ)
    {i : ℕ} (hi : i < N) :
    min (v i) 0 * netFlux N K h v i ≤ K * ∑ j ∈ Finset.range N, (min (v j) 0) ^ 2 := by
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ j ∈ Finset.range N, (min (v j) 0) ^ 2 := ⟨_, rfl⟩
  rw [← hSdef]
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hS : ∀ j < N, (min (v j) 0) ^ 2 ≤ S := fun j hj => by
    rw [hSdef]
    exact Finset.single_le_sum (f := fun j => (min (v j) 0) ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_range.mpr hj)
  have hKS : 0 ≤ K * S / 2 := div_nonneg (mul_nonneg hK hS0) (by norm_num)
  have hL : min (v i) 0 * (if 0 < i then K * (v (i - 1) - v i) else 0) ≤ K * S / 2 := by
    split_ifs with h0
    · have h3 := mul_le_mul_of_nonneg_left (negPart_mul_sub_le (v i) (v (i - 1))) hK
      have h4 := mul_le_mul_of_nonneg_left (hS (i - 1) (by omega)) hK
      linarith
    · rw [mul_zero]
      exact hKS
  have hR : min (v i) 0 * (if i + 1 < N then K * (v (i + 1) - v i) else -(h * v i)) ≤
      K * S / 2 := by
    split_ifs with h1
    · have h3 := mul_le_mul_of_nonneg_left (negPart_mul_sub_le (v i) (v (i + 1))) hK
      have h4 := mul_le_mul_of_nonneg_left (hS (i + 1) h1) hK
      linarith
    · have hpa : 0 ≤ min (v i) 0 * v i := by
        rcases le_total (v i) 0 with ha | ha
        · rw [min_eq_left ha]
          nlinarith
        · simp [min_eq_right ha]
      have := mul_nonneg hh hpa
      linarith
  show min (v i) 0 * ((if 0 < i then K * (v (i - 1) - v i) else 0) +
    (if i + 1 < N then K * (v (i + 1) - v i) else -(h * v i))) ≤ K * S
  rw [mul_add]
  linarith

/-- **Discrete comparison principle.** If `c w' ≥ netFlux w` for `t > 0` (a supersolution of the
cell balance) and `w ≥ 0` initially, then `w ≥ 0` for all `t ≥ 0`. -/
theorem nonneg_of_supersolution {N : ℕ} {c K h : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hh : 0 ≤ h)
    (w : ℕ → ℝ → ℝ) (hcont : ∀ i < N, ContinuousOn (w i) (Set.Ici 0))
    (hsuper : ∀ i < N, ∀ t > 0,
      ∃ d, HasDerivAt (w i) d t ∧ netFlux N K h (fun j => w j t) i ≤ c * d)
    (hinit : ∀ i < N, 0 ≤ w i 0) :
    ∀ i < N, ∀ t, 0 ≤ t → 0 ≤ w i t := by
  have hd : ∀ j < N, ∀ t > 0, HasDerivAt (w j) (deriv (w j) t) t := fun j hj t ht => by
    obtain ⟨d, hdj, -⟩ := hsuper j hj t ht
    exact hdj.differentiableAt.hasDerivAt
  have hle : ∀ j < N, ∀ t > 0, netFlux N K h (fun k => w k t) j ≤ c * deriv (w j) t :=
    fun j hj t ht => by
      obtain ⟨d, hdj, hl⟩ := hsuper j hj t ht
      rw [hdj.deriv]
      exact hl
  have hnsq : Continuous (fun x : ℝ => (min x 0) ^ 2) :=
    continuous_iff_continuousAt.2 fun x => (CoelestisShared.RealElementary.hasDerivAt_min_sq x).continuousAt
  have hEcont : ContinuousOn (fun t => ∑ j ∈ Finset.range N, (min (w j t) 0) ^ 2) (Set.Ici 0) :=
    continuousOn_finsetSum _ fun j hj => hnsq.comp_continuousOn (hcont j (Finset.mem_range.mp hj))
  have hEder : ∀ t > 0, HasDerivAt (fun t => ∑ j ∈ Finset.range N, (min (w j t) 0) ^ 2)
      (∑ j ∈ Finset.range N, 2 * min (w j t) 0 * deriv (w j) t) t := fun t ht =>
    HasDerivAt.fun_sum fun j hj =>
      (CoelestisShared.RealElementary.hasDerivAt_min_sq (w j t)).comp t (hd j (Finset.mem_range.mp hj) t ht)
  have hEbound : ∀ t > 0, ∑ j ∈ Finset.range N, 2 * min (w j t) 0 * deriv (w j) t ≤
      2 * K * N / c * ∑ j ∈ Finset.range N, (min (w j t) 0) ^ 2 := by
    intro t ht
    have hterm : ∀ j ∈ Finset.range N, 2 * min (w j t) 0 * deriv (w j) t ≤
        2 * K * (∑ k ∈ Finset.range N, (min (w k t) 0) ^ 2) / c := by
      intro j hj
      have hjN := Finset.mem_range.mp hj
      have hp : min (w j t) 0 ≤ 0 := min_le_right _ _
      have h1 : min (w j t) 0 * (c * deriv (w j) t) ≤
          min (w j t) 0 * netFlux N K h (fun k => w k t) j :=
        mul_le_mul_of_nonpos_left (hle j hjN t ht) hp
      have h2 : min (w j t) 0 * netFlux N K h (fun k => w k t) j ≤
          K * ∑ k ∈ Finset.range N, (min (w k t) 0) ^ 2 :=
        negPart_mul_netFlux_le hK hh (fun k => w k t) hjN
      rw [le_div_iff₀ hc]
      linarith
    calc ∑ j ∈ Finset.range N, 2 * min (w j t) 0 * deriv (w j) t
        ≤ ∑ j ∈ Finset.range N, 2 * K * (∑ k ∈ Finset.range N, (min (w k t) 0) ^ 2) / c :=
          Finset.sum_le_sum hterm
      _ = 2 * K * N / c * ∑ j ∈ Finset.range N, (min (w j t) 0) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hFder : ∀ t > 0, HasDerivAt
      (fun t => Real.exp (-(2 * K * N / c) * t) * ∑ j ∈ Finset.range N, (min (w j t) 0) ^ 2)
      (Real.exp (-(2 * K * N / c) * t) * (-(2 * K * N / c) * 1) *
          (∑ j ∈ Finset.range N, (min (w j t) 0) ^ 2) +
        Real.exp (-(2 * K * N / c) * t) *
          ∑ j ∈ Finset.range N, 2 * min (w j t) 0 * deriv (w j) t) t := fun t ht =>
    (((hasDerivAt_id' (x := t)).const_mul (-(2 * K * N / c))).exp).fun_mul (hEder t ht)
  have hF : AntitoneOn
      (fun t => Real.exp (-(2 * K * N / c) * t) * ∑ j ∈ Finset.range N, (min (w j t) 0) ^ 2)
      (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-(2 * K * N / c) * t)).continuousOn.mul
        hEcont
    · rw [interior_Ici]
      exact fun t ht => (hFder t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hFder t ht).deriv]
      have hpos := Real.exp_pos (-(2 * K * N / c) * t)
      have hm := mul_le_mul_of_nonneg_left (hEbound t ht) hpos.le
      linarith
  intro i hi t ht
  have hz : ∑ j ∈ Finset.range N, (min (w j 0) 0) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj => by
      simp [min_eq_right (hinit j (Finset.mem_range.mp hj))]
  have hFt : Real.exp (-(2 * K * N / c) * t) * ∑ j ∈ Finset.range N, (min (w j t) 0) ^ 2 ≤
      Real.exp (-(2 * K * N / c) * 0) * ∑ j ∈ Finset.range N, (min (w j 0) 0) ^ 2 :=
    hF (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [hz] at hFt
  have hSt : ∑ j ∈ Finset.range N, (min (w j t) 0) ^ 2 ≤ 0 := by
    by_contra hcon
    push_neg at hcon
    have := mul_pos (Real.exp_pos (-(2 * K * N / c) * t)) hcon
    linarith
  have hi_le : (min (w i t) 0) ^ 2 ≤ ∑ j ∈ Finset.range N, (min (w j t) 0) ^ 2 :=
    Finset.single_le_sum (f := fun j => (min (w j t) 0) ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_range.mpr hi)
  by_contra hneg
  push_neg at hneg
  rw [min_eq_left hneg.le] at hi_le
  nlinarith [sq_pos_of_neg hneg]

/-! ### The lumped-capacitance bound -/

/-- Two-sided bound for a non-negative initial excess temperature. -/
private lemma bound_of_nonneg {N : ℕ} {c K h θ₀ : ℝ} (hc : 0 < c) (hK : 0 < K) (hh : 0 ≤ h)
    (hθ₀ : 0 ≤ θ₀) (θ : ℕ → ℝ → ℝ)
    (hcont : ∀ i < N, ContinuousOn (θ i) (Set.Ici 0))
    (hode : ∀ i < N, ∀ t > 0, HasDerivAt (θ i) (netFlux N K h (fun j => θ j t) i / c) t)
    (hinit : ∀ i < N, θ i 0 = θ₀) {i : ℕ} (hi : i < N) {t : ℝ} (ht : 0 ≤ t) :
    θ₀ * Real.exp (-lumpedRate N c h * t) - 1 / 2 * biotNumber N K h * θ₀ ≤ θ i t ∧
      θ i t ≤ θ₀ * Real.exp (-lumpedRate N c h * t) + 3 / 2 * biotNumber N K h * θ₀ := by
  have hN1' : 1 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hN0 : (0 : ℝ) < N := by linarith
  have hNnn : (0 : ℝ) ≤ N := hN0.le
  have hhN : 0 ≤ h * (N : ℝ) := mul_nonneg hh hNnn
  have hD : 0 < K + h * N := by linarith
  have hD2 : 0 < 2 * K + h * N := by linarith
  -- Biot number and lumped rate
  have hB : K * biotNumber N K h = h * N := by
    rw [biotNumber, mul_comm K]
    exact div_mul_cancel₀ _ hK.ne'
  have hB0 : 0 ≤ biotNumber N K h := by
    rw [biotNumber]
    exact div_nonneg hhN hK.le
  have hlam' : lumpedRate N c h * ((N : ℝ) * c) = h := by
    rw [lumpedRate]
    exact div_mul_cancel₀ _ (mul_pos hN0 hc).ne'
  have hlam0 : 0 ≤ lumpedRate N c h := by
    rw [lumpedRate]
    exact div_nonneg hh (mul_pos hN0 hc).le
  -- barrier constants
  have h8D : 0 < 8 * (N : ℝ) * (K + h * N) := mul_pos (mul_pos (by norm_num) hN0) hD
  obtain ⟨β, hβ, hβ0⟩ : ∃ β : ℝ, β * (8 * (N : ℝ) * (K + h * N)) = h ∧ 0 ≤ β :=
    ⟨h / (8 * (N : ℝ) * (K + h * N)), div_mul_cancel₀ _ h8D.ne', div_nonneg hh h8D.le⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, c * μ = 8 * K * β := ⟨8 * K * β / c, mul_div_cancel₀ _ hc.ne'⟩
  have hμ0 : 0 ≤ μ := by
    have h1 : c * 0 ≤ c * μ := by
      rw [mul_zero, hμ]
      exact mul_nonneg (mul_nonneg (by norm_num) hK.le) hβ0
    exact le_of_mul_le_mul_left h1 hc
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A * (2 * K + h * N) = 2 * (K + h * N) :=
    ⟨2 * (K + h * N) / (2 * K + h * N), div_mul_cancel₀ _ hD2.ne'⟩
  have h8γ : 0 < 8 * K * N + h * (2 * (N : ℝ) - 1) ^ 2 := by
    have : 0 < 8 * K * (N : ℝ) := mul_pos (mul_pos (by norm_num) hK) hN0
    have : 0 ≤ h * (2 * (N : ℝ) - 1) ^ 2 := mul_nonneg hh (sq_nonneg _)
    linarith
  obtain ⟨γ, hγ, hγ0⟩ : ∃ γ : ℝ, γ * (8 * K * N + h * (2 * (N : ℝ) - 1) ^ 2) = h ∧ 0 ≤ γ :=
    ⟨h / (8 * K * N + h * (2 * (N : ℝ) - 1) ^ 2), div_mul_cancel₀ _ h8γ.ne',
      div_nonneg hh h8γ.le⟩
  -- the lumped rate is `μ (1 + Bi)`
  have hmuRate : lumpedRate N c h = μ * (1 + biotNumber N K h) := by
    have h1 : c * (N : ℝ) * (lumpedRate N c h - μ * (1 + biotNumber N K h)) = 0 := by
      linear_combination hlam' - (N : ℝ) * (1 + biotNumber N K h) * hμ - hβ -
        8 * β * (N : ℝ) * hB
    have h3 := (mul_eq_zero.mp h1).resolve_left (mul_pos hc hN0).ne'
    linarith
  -- bounds on `A`
  have hA1 : 1 ≤ A := by
    have h1 : 0 * (2 * K + h * N) ≤ (A - 1) * (2 * K + h * N) := by
      rw [zero_mul]
      linarith
    linarith [le_of_mul_le_mul_right h1 hD2]
  have hA2 : A ≤ 1 + biotNumber N K h / 2 := by
    have h1 : K * (2 * (A - 1)) ≤ K * biotNumber N K h := by
      have : 0 ≤ (A - 1) * (h * N) := mul_nonneg (by linarith) hhN
      linarith
    linarith [le_of_mul_le_mul_left h1 hK]
  have hsqN : ∀ j < N, (2 * (j : ℝ) + 1) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
    intro j hj
    have hj' : j + 1 ≤ N := hj
    have hj1 : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj'
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * N - (2 * j + 1))
      (by linarith : (0 : ℝ) ≤ 2 * N + (2 * j + 1))]
  have hAP : ∀ j < N, 1 ≤ A * quadProfile β j := by
    intro j hj
    have hA4 : A * (1 - 4 * β * (N : ℝ) ^ 2) = 1 := by
      have h1 : (A * (1 - 4 * β * (N : ℝ) ^ 2) - 1) * (2 * (K + h * N)) = 0 := by
        linear_combination hA - A * (N : ℝ) * hβ
      have h2 := (mul_eq_zero.mp h1).resolve_right (by linarith : (0 : ℝ) < 2 * (K + h * N)).ne'
      linarith
    have h3 : 0 ≤ A * (β * (4 * (N : ℝ) ^ 2 - (2 * j + 1) ^ 2)) :=
      mul_nonneg (by linarith) (mul_nonneg hβ0 (by linarith [hsqN j hj]))
    simp only [quadProfile]
    linarith
  -- upper barrier
  have hup := nonneg_of_supersolution hc hK.le hh
    (fun j s => θ₀ * A * Real.exp (-μ * s) * quadProfile β j - θ j s)
    (fun j hj => ((by fun_prop : Continuous fun s : ℝ =>
      θ₀ * A * Real.exp (-μ * s) * quadProfile β j).continuousOn).sub (hcont j hj))
    (fun j hj s hs => ⟨_,
      (((((hasDerivAt_id' (x := s)).const_mul (-μ)).exp).const_mul (θ₀ * A)).mul_const
        (quadProfile β j)).fun_sub (hode j hj s hs), by
      have hP := upper_profile hK.le hh hβ0 hβ hj
      have hs0 : 0 ≤ θ₀ * A * Real.exp (-μ * s) :=
        mul_nonneg (mul_nonneg hθ₀ (by linarith)) (Real.exp_pos _).le
      have e1 : netFlux N K h (fun k => θ₀ * A * Real.exp (-μ * s) * quadProfile β k - θ k s) j =
          θ₀ * A * Real.exp (-μ * s) * netFlux N K h (quadProfile β) j -
            netFlux N K h (fun k => θ k s) j :=
        netFlux_smul_sub _ _ _ _
      have e2 : c * (netFlux N K h (fun k => θ k s) j / c) = netFlux N K h (fun k => θ k s) j :=
        mul_div_cancel₀ _ hc.ne'
      have e3 := mul_le_mul_of_nonneg_left hP hs0
      have e4 : c * (θ₀ * A * (Real.exp (-μ * s) * (-μ * 1)) * quadProfile β j) =
          θ₀ * A * Real.exp (-μ * s) * (-(8 * K * β) * quadProfile β j) := by
        linear_combination (-(θ₀ * A * Real.exp (-μ * s) * quadProfile β j)) * hμ
      show netFlux N K h (fun k => θ₀ * A * Real.exp (-μ * s) * quadProfile β k - θ k s) j ≤
        c * (θ₀ * A * (Real.exp (-μ * s) * (-μ * 1)) * quadProfile β j -
          netFlux N K h (fun k => θ k s) j / c)
      linarith⟩)
    (fun j hj => by
      show 0 ≤ θ₀ * A * Real.exp (-μ * 0) * quadProfile β j - θ j 0
      rw [hinit j hj, mul_zero, Real.exp_zero, mul_one]
      have := mul_le_mul_of_nonneg_left (hAP j hj) hθ₀
      linarith)
  -- lower barrier
  have hlow := nonneg_of_supersolution hc hK.le hh
    (fun j s => θ j s - θ₀ * Real.exp (-lumpedRate N c h * s) * quadProfile γ j)
    (fun j hj => (hcont j hj).sub ((by fun_prop : Continuous fun s : ℝ =>
      θ₀ * Real.exp (-lumpedRate N c h * s) * quadProfile γ j).continuousOn))
    (fun j hj s hs => ⟨_,
      (hode j hj s hs).fun_sub
        (((((hasDerivAt_id' (x := s)).const_mul (-lumpedRate N c h)).exp).const_mul θ₀).mul_const
          (quadProfile γ j)), by
      have hl := lower_profile hh hγ0 hγ hj
      have e5 : (N : ℝ) * (-(c * lumpedRate N c h) * quadProfile γ j) = -h * quadProfile γ j := by
        linear_combination (-quadProfile γ j) * hlam'
      have hQ : -(c * lumpedRate N c h) * quadProfile γ j ≤ netFlux N K h (quadProfile γ) j :=
        le_of_mul_le_mul_left (by rw [e5]; exact hl) hN0
      have hs0 : 0 ≤ θ₀ * Real.exp (-lumpedRate N c h * s) :=
        mul_nonneg hθ₀ (Real.exp_pos _).le
      have e1 : netFlux N K h
          (fun k => θ k s - θ₀ * Real.exp (-lumpedRate N c h * s) * quadProfile γ k) j =
          netFlux N K h (fun k => θ k s) j -
            θ₀ * Real.exp (-lumpedRate N c h * s) * netFlux N K h (quadProfile γ) j :=
        netFlux_sub_smul _ _ _ _
      have e2 : c * (netFlux N K h (fun k => θ k s) j / c) = netFlux N K h (fun k => θ k s) j :=
        mul_div_cancel₀ _ hc.ne'
      have e3 := mul_le_mul_of_nonneg_left hQ hs0
      have e4 : c * (θ₀ * (Real.exp (-lumpedRate N c h * s) * (-lumpedRate N c h * 1)) *
          quadProfile γ j) = θ₀ * Real.exp (-lumpedRate N c h * s) *
            (-(c * lumpedRate N c h) * quadProfile γ j) := by ring
      show netFlux N K h
          (fun k => θ k s - θ₀ * Real.exp (-lumpedRate N c h * s) * quadProfile γ k) j ≤
        c * (netFlux N K h (fun k => θ k s) j / c -
          θ₀ * (Real.exp (-lumpedRate N c h * s) * (-lumpedRate N c h * 1)) * quadProfile γ j)
      linarith⟩)
    (fun j hj => by
      show 0 ≤ θ j 0 - θ₀ * Real.exp (-lumpedRate N c h * 0) * quadProfile γ j
      rw [hinit j hj, mul_zero, Real.exp_zero, mul_one]
      simp only [quadProfile]
      nlinarith [mul_nonneg hθ₀ (mul_nonneg hγ0 (sq_nonneg (2 * (j : ℝ) + 1)))])
  have hup' : 0 ≤ θ₀ * A * Real.exp (-μ * t) * quadProfile β i - θ i t := hup i hi t ht
  have hlow' : 0 ≤ θ i t - θ₀ * Real.exp (-lumpedRate N c h * t) * quadProfile γ i :=
    hlow i hi t ht
  constructor
  · -- lower bound
    have hQ : 1 - biotNumber N K h / 2 ≤ quadProfile γ i := by
      simp only [quadProfile]
      have h1 : 8 * K * γ * N ≤ h := by
        have := mul_nonneg hγ0 (mul_nonneg hh (sq_nonneg (2 * (N : ℝ) - 1)))
        linarith
      have h2 : K * (2 * (γ * (2 * (i : ℝ) + 1) ^ 2)) ≤ K * biotNumber N K h := by
        have h3 := mul_le_mul_of_nonneg_left (hsqN i hi) (mul_nonneg hK.le hγ0)
        have h4 := mul_le_mul_of_nonneg_left h1 hNnn
        linarith
      have := le_of_mul_le_mul_left h2 hK
      linarith
    have he : Real.exp (-lumpedRate N c h * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hlam0 ht])
    have he0 := Real.exp_pos (-lumpedRate N c h * t)
    have k1 := mul_le_mul_of_nonneg_left hQ (mul_nonneg hθ₀ he0.le)
    have k2 := mul_le_mul_of_nonneg_left he (mul_nonneg hθ₀ hB0)
    linarith
  · -- upper bound
    have hP1 : quadProfile β i ≤ 1 := by
      simp only [quadProfile]
      nlinarith [mul_nonneg hβ0 (sq_nonneg (2 * (i : ℝ) + 1))]
    have hAe0 : 0 ≤ θ₀ * A * Real.exp (-μ * t) :=
      mul_nonneg (mul_nonneg hθ₀ (by linarith)) (Real.exp_pos _).le
    have k1 := mul_le_mul_of_nonneg_left hP1 hAe0
    have k2 := mul_le_mul_of_nonneg_left (exp_gap hμ0 hB0 ht hA1 hA2) hθ₀
    rw [hmuRate]
    linarith

/-- **Lumped-capacitance bound.** In the `N`-cell finite-volume slab with Robin (convective)
cooling and uniform initial excess temperature `θ₀`, every cell temperature stays within
`(3/2) · Bi · |θ₀|` of the lumped solution `θ₀ e^{−λ t}`, for all `t ≥ 0`, uniformly in `N`. -/
theorem lumped_capacitance_sup_bound {N : ℕ} {c K h θ₀ : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hh : 0 ≤ h) (θ : ℕ → ℝ → ℝ)
    (hcont : ∀ i < N, ContinuousOn (θ i) (Set.Ici 0))
    (hode : ∀ i < N, ∀ t > 0, HasDerivAt (θ i) (netFlux N K h (fun j => θ j t) i / c) t)
    (hinit : ∀ i < N, θ i 0 = θ₀) :
    ∀ i < N, ∀ t, 0 ≤ t →
      |θ i t - θ₀ * Real.exp (-lumpedRate N c h * t)| ≤ 3 / 2 * biotNumber N K h * |θ₀| := by
  intro i hi t ht
  have hB0 : 0 ≤ biotNumber N K h := by
    rw [biotNumber]
    exact div_nonneg (mul_nonneg hh (Nat.cast_nonneg N)) hK.le
  rcases le_total 0 θ₀ with hθ | hθ
  · obtain ⟨h1, h2⟩ := bound_of_nonneg hc hK hh hθ θ hcont hode hinit hi ht
    have hm := mul_nonneg hB0 hθ
    rw [abs_of_nonneg hθ, abs_le]
    constructor <;> linarith
  · have hode' : ∀ j < N, ∀ s > 0,
        HasDerivAt (fun s => -θ j s) (netFlux N K h (fun k => -θ k s) j / c) s := by
      intro j hj s hs
      convert (hode j hj s hs).fun_neg using 1
      rw [netFlux_neg, neg_div]
    obtain ⟨h1, h2⟩ : -θ₀ * Real.exp (-lumpedRate N c h * t) - 1 / 2 * biotNumber N K h * -θ₀ ≤
        -θ i t ∧ -θ i t ≤ -θ₀ * Real.exp (-lumpedRate N c h * t) +
          3 / 2 * biotNumber N K h * -θ₀ :=
      bound_of_nonneg hc hK hh (neg_nonneg.mpr hθ) (fun j s => -θ j s)
      (fun j hj => (hcont j hj).neg) hode'
      (fun j hj => by
        show -θ j 0 = -θ₀
        rw [hinit j hj]) hi ht
    have hm := mul_nonneg hB0 (neg_nonneg.mpr hθ)
    rw [abs_of_nonpos hθ, abs_le]
    constructor <;> linarith

end Coelestis.ChemicalEngineering
