import Coelestis.CriticalPhenomena.BerlinKacExactFreeEnergy

/-!
# CP-19 · Berlin–Kac spherical model: free boundary conditions give the same free energy

**Theory.** The Berlin–Kac spherical model with nearest-neighbour coupling. Last round
(`BerlinKacExactFreeEnergy`, CP-19.1–.8) proved the exact free energy and "analytic iff `d ≤ 2`"
along the periodic tori `(ℤ/(L+1))^d`. Here the lattice `ℤ^d` is exhausted instead by the boxes
`Λ_L = {0, …, L}^d` with **free boundary conditions**: only the bonds inside the box are kept, that
is the torus bond sum `∑ₓ ∑ⱼ sₓ s_{x+eⱼ}` without the wrap-around bonds (`xⱼ = L`). With the
spherical constraint this is the same as the Dirichlet (zero outside the box) gradient form, up to
the constant `exp (N β d)`.

**Setting and assumptions.** `d, L ∈ ℕ`, `N = (L+1)^d` sites, hard spherical constraint
`∑ sₓ² = N` written on the unit sphere (`berlinKacHardPartition` conventions of CP-55/CP-59, with
the surface-measure normalisation `(N/2) log N`). The free-boundary coupling matrix is diagonalised
by the product sine basis `∏ⱼ sin (π (xⱼ+1)(kⱼ+1)/(L+2))`, with gaps
`g_box(k) = ∑ⱼ (1 - cos (π (kⱼ+1)/(L+2)))` (`berlinKacBoxGap`). No assumption on `β` or `d` is
needed for the comparison; the limits use `d ≥ 1`, `β > 0`.

**Results.**
* `berlinKac_box_torus_freeEnergy_sub_le` (CP-19.10): for every `d, L, β` the per-site
  hard-sphere log-partition functions with the box spectrum and with the torus spectrum differ by
  at most `|β| d π / (2 (L+2))`.
* `berlinKac_box_freeEnergy_limit_formula` (CP-19.9): hence the box limit is the torus limit
  `ψ_d(β)/2 + log (2π/β)/2`, for every `d ≥ 1` and `β > 0`.
* `berlinKac_box_nn_partition_eq` (CP-19.11): the real-space free-boundary partition integral is
  `exp (N β d)` times the diagonal integral with couplings `-2β g_box`.
* `berlinKac_box_nn_freeEnergy_limit_formula` (CP-19.12): the real-space free-boundary free energy
  tends to `β d + ψ_d(2β)/2 + log (2π/(2β))/2`, the same limit as on the torus (CP-19.2).
* `berlinKac_box_torus_nn_freeEnergy_sub_le` (CP-19.13): free and periodic boundary conditions
  change the real-space per-site free energy by at most `|β| d π / (L+2)`, for every `L`.
* `berlinKac_box_nn_physicalFreeEnergy_analytic_iff` (CP-19.14): the free-boundary thermodynamic
  free energy is real-analytic on `(0, ∞)` iff `d ≤ 2`.

**Proof sketch.** (i) Pair the box modes with the torus modes of the same side coordinatewise:
odd `a` goes to `(a+1)/2`, even `a = 2k` to `-k mod (L+1)`. The paired angles
`π(a+1)/(L+2)` and `2π m/(L+1)` (up to `cos (2π - x) = cos x`) differ by at most `π/(L+2)`, so the
gaps differ by at most `d π/(L+2)` mode by mode. The hard-sphere integral is invariant under
relabelling the modes (rotation invariance, CP-55), monotone in the couplings, and a constant
shift `c` of all couplings multiplies it by `exp (N c/2)` (the constraint `∑ ω² = 1`). This
sandwiches the box integral between `exp (∓ N |β| d π/(2(L+2)))` times the torus integral.
(ii) The one-dimensional sine vectors are eigenvectors of the path adjacency
(`sin (aθ) + sin ((a+2)θ) = 2 cos θ sin ((a+1)θ)`, with `sin 0 = sin ((L+2)θ) = 0`); they are
orthogonal because the eigenvalues `2 cos θₖ` are distinct and the path matrix is symmetric.
Normalised, their products give an orthogonal matrix `U` with `K_box = U diag(μ) Uᵀ`; equal
characteristic polynomials and `berlinKacHard_matrix_eq` (CP-55) give the partition identity.

**Not covered.** General exhaustions (non-cubic boxes, other shapes), Neumann (free gradient-form)
boundary conditions in real space, and boundary fields; critical exponents and magnetisation.

Catalogue: CP-19 (exact free energy on `ℤ^d`, phase transition iff `d > 2`), CP-19.9–CP-19.14.
-/

open MeasureTheory Filter Set Real Metric
open scoped Topology Matrix

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- Gaps of the free-boundary box `{0, …, L}^d`: the nearest-neighbour coupling matrix of the box
(bonds inside the box only) has the sine eigenvectors `∏ⱼ sin (π (xⱼ + 1)(kⱼ + 1)/(L + 2))` with
eigenvalues `2 ∑ⱼ cos (π (kⱼ + 1)/(L + 2)) = 2d - 2 g_box(k)`, `k ∈ {0, …, L}^d`. -/
noncomputable def berlinKacBoxGap (d L : ℕ) (k : Fin d → Fin (L + 1)) : ℝ :=
  ∑ j, (1 - Real.cos (π * ((k j).val + 1 : ℝ) / (L + 2 : ℝ)))

/-- Hard spherical-constraint partition integral of the real-space nearest-neighbour model on the
box `{0, …, L}^d` with free boundary conditions: the torus bond sum `∑ₓ ∑ⱼ ωₓ ω_{x+eⱼ}` without
the wrap-around bonds (those with `xⱼ = L`). With `s = √N ω` the exponent is
`β ∑_{⟨xy⟩ ⊂ box} sₓ s_y` on `∑ sₓ² = N`, `N = (L+1)^d`. -/
noncomputable def berlinKacBoxNNPartition (d L : ℕ) (β : ℝ) : ℝ :=
  ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d → Fin (L + 1))) 1,
    Real.exp ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β *
      ∑ x, ∑ j, if (x j).val < L then
        (ω : EuclideanSpace ℝ (Fin d → Fin (L + 1))) x *
          (ω : EuclideanSpace ℝ (Fin d → Fin (L + 1))) (x + Pi.single j 1) else 0)
    ∂(volume : Measure (EuclideanSpace ℝ (Fin d → Fin (L + 1)))).toSphere

section HardTools

variable {ι : Type*} [Fintype ι]

private lemma bkb_unit_sum_sq (ω : sphere (0 : EuclideanSpace ℝ ι) 1) :
    ∑ i, (ω : EuclideanSpace ℝ ι) i ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (ω : EuclideanSpace ℝ ι)
  rw [norm_eq_of_mem_sphere ω, one_pow] at h
  exact h.symm

private lemma bkb_hard_shift (lam : ι → ℝ) (c : ℝ) :
    berlinKacHardPartition (fun i => c + lam i) =
      Real.exp ((Fintype.card ι : ℝ) / 2 * c) * berlinKacHardPartition lam := by
  unfold berlinKacHardPartition
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [berlinKacQuad, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    bkb_unit_sum_sq ω, mul_one, mul_add, Real.exp_add]

private lemma bkb_hard_integrable (lam : ι → ℝ) :
    Integrable (fun ω : sphere (0 : EuclideanSpace ℝ ι) 1 =>
      Real.exp ((Fintype.card ι : ℝ) / 2 * berlinKacQuad lam ω))
      (volume : Measure (EuclideanSpace ℝ ι)).toSphere :=
  (Real.continuous_exp.comp (continuous_const.mul
    ((continuous_berlinKacQuad lam).comp continuous_subtypeVal))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma bkb_hard_pos [Nonempty ι] (lam : ι → ℝ) :
    0 < berlinKacHardPartition lam := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : Nontrivial (EuclideanSpace ℝ ι) := by
    refine nontrivial_of_ne (EuclideanSpace.single i (1 : ℝ)) 0 fun h => ?_
    have := congrArg (fun v : EuclideanSpace ℝ ι => v i) h
    simp at this
  have : NeZero ((volume : Measure (EuclideanSpace ℝ ι)).toSphere) :=
    ⟨Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ ι)))⟩
  unfold berlinKacHardPartition
  exact integral_exp_pos (bkb_hard_integrable lam)

/-- Monotonicity of the hard-sphere integral in the couplings. -/
private lemma bkb_hard_mono {lam mu : ι → ℝ} (h : ∀ i, lam i ≤ mu i) :
    berlinKacHardPartition lam ≤ berlinKacHardPartition mu := by
  unfold berlinKacHardPartition
  refine integral_mono (bkb_hard_integrable lam) (bkb_hard_integrable mu) fun ω => ?_
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold berlinKacQuad
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- Relabelling the modes does not change the hard-sphere integral. -/
private lemma bkb_hard_reindex [Nonempty ι] (e : ι ≃ ι) (lam : ι → ℝ) :
    berlinKacHardPartition (fun i => lam (e i)) = berlinKacHardPartition lam := by
  have h := berlinKac_toSphere_integral_isometry (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)
    (fun y => Real.exp ((Fintype.card ι : ℝ) / 2 * berlinKacQuad lam y))
  unfold berlinKacHardPartition
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [berlinKacQuad]
  congr 2
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

end HardTools

section Compare

variable {L : ℕ}

/-- Pairing of box modes with torus modes of the same side: odd `a` goes to `(a+1)/2`, even
`a = 2k` to `-k mod (L+1)`. -/
private def bkbPerm (L : ℕ) (a : Fin (L + 1)) : Fin (L + 1) :=
  if _h1 : a.val % 2 = 1 then ⟨(a.val + 1) / 2, by omega⟩
  else if _h2 : a.val = 0 then ⟨0, by omega⟩ else ⟨L + 1 - a.val / 2, by omega⟩

private lemma bkbPerm_injective (L : ℕ) : Function.Injective (bkbPerm L) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.ext_iff] at h ⊢
  unfold bkbPerm at h
  split_ifs at h <;> simp only at h <;> omega

private noncomputable def bkbPermEquiv (L : ℕ) : Fin (L + 1) ≃ Fin (L + 1) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (bkbPerm_injective L))

private lemma bkb_angle_bound (p q : ℝ)
    (hr : |2 * p * ((L : ℝ) + 2) - q * ((L : ℝ) + 1)| ≤ (L : ℝ) + 1) :
    |2 * π * p / ((L : ℝ) + 1) - π * q / ((L : ℝ) + 2)| ≤ π / ((L : ℝ) + 2) := by
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hL2 : (0 : ℝ) < (L : ℝ) + 2 := by positivity
  have key : 2 * π * p / ((L : ℝ) + 1) - π * q / ((L : ℝ) + 2) =
      π * (2 * p * ((L : ℝ) + 2) - q * ((L : ℝ) + 1)) / (((L : ℝ) + 1) * ((L : ℝ) + 2)) := by
    field_simp
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((L : ℝ) + 1) * ((L : ℝ) + 2)),
    abs_mul, abs_of_pos pi_pos, div_le_div_iff₀ (by positivity) hL2]
  have := mul_le_mul_of_nonneg_left hr pi_pos.le
  nlinarith

private lemma bkb_coord_bound (a : Fin (L + 1)) :
    |(1 - Real.cos (π * ((a.val : ℝ) + 1) / ((L : ℝ) + 2))) -
      (1 - Real.cos (2 * π * ((bkbPerm L a).val : ℝ) / ((L : ℝ) + 1)))| ≤ π / ((L : ℝ) + 2) := by
  have ha := a.isLt
  rw [show ∀ u v : ℝ, (1 - u) - (1 - v) = v - u by intros; ring]
  unfold bkbPerm
  split_ifs with h1 h2
  · -- odd: `a + 1 = 2 m`
    have hm : ((((a.val + 1) / 2 : ℕ)) : ℝ) * 2 = (a.val : ℝ) + 1 := by
      have : (a.val + 1) / 2 * 2 = a.val + 1 := by omega
      exact_mod_cast this
    have haL : (a.val : ℝ) + 1 ≤ (L : ℝ) + 1 := by exact_mod_cast (by omega : a.val + 1 ≤ L + 1)
    refine (Real.abs_cos_sub_cos_le _ _).trans (bkb_angle_bound _ _ ?_)
    rw [← hm]
    rw [show 2 * (((a.val + 1) / 2 : ℕ) : ℝ) * ((L : ℝ) + 2) -
        (((a.val + 1) / 2 : ℕ) : ℝ) * 2 * ((L : ℝ) + 1) = (((a.val + 1) / 2 : ℕ) : ℝ) * 2 by ring]
    rw [abs_of_nonneg (by positivity)]
    linarith
  · -- `a = 0`
    have h0 : (a.val : ℝ) = 0 := by exact_mod_cast h2
    refine (Real.abs_cos_sub_cos_le _ _).trans (bkb_angle_bound 0 _ ?_)
    · simp only [mul_zero, zero_mul, zero_sub, abs_neg]
      rw [h0, zero_add, one_mul, abs_of_pos (by positivity)]
  · -- even, nonzero: `a = 2k`, torus index `L + 1 - k`
    have hk : ((a.val / 2 : ℕ) : ℝ) * 2 = (a.val : ℝ) := by
      have : a.val / 2 * 2 = a.val := by omega
      exact_mod_cast this
    have hle : a.val / 2 ≤ L + 1 := by omega
    have hcos : Real.cos (2 * π * (((L + 1 - a.val / 2 : ℕ)) : ℝ) / ((L : ℝ) + 1)) =
        Real.cos (2 * π * ((a.val / 2 : ℕ) : ℝ) / ((L : ℝ) + 1)) := by
      rw [Nat.cast_sub hle]
      have hL1 : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hL1, show 2 * π * ((L : ℝ) + 1 - ((a.val / 2 : ℕ) : ℝ)) / ((L : ℝ) + 1) =
        2 * π - 2 * π * ((a.val / 2 : ℕ) : ℝ) / ((L : ℝ) + 1) by field_simp]
      exact Real.cos_two_pi_sub _
    rw [hcos]
    refine (Real.abs_cos_sub_cos_le _ _).trans (bkb_angle_bound _ _ ?_)
    have haL : (a.val : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : a.val ≤ L)
    have ha0 : (0 : ℝ) ≤ (a.val : ℝ) := by positivity
    rw [abs_le]
    constructor <;> nlinarith [hk]

/-- The coordinatewise pairing of box modes with torus modes. -/
private noncomputable def bkbPermPi (d L : ℕ) :
    (Fin d → Fin (L + 1)) ≃ (Fin d → Fin (L + 1)) :=
  Equiv.piCongrRight fun _ => bkbPermEquiv L

private lemma bkbPermPi_apply (d : ℕ) (k : Fin d → Fin (L + 1)) (j : Fin d) :
    bkbPermPi d L k j = bkbPerm L (k j) := by
  simp [bkbPermPi, bkbPermEquiv]

private lemma bkb_gap_bound (d : ℕ) (k : Fin d → Fin (L + 1)) :
    |berlinKacBoxGap d L k - berlinKacTorusGap d L (bkbPermPi d L k)| ≤
      (d : ℝ) * (π / ((L : ℝ) + 2)) := by
  unfold berlinKacBoxGap berlinKacTorusGap
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _j : Fin d, π / ((L : ℝ) + 2) := Finset.sum_le_sum fun j _ => by
          have h := bkb_coord_bound (L := L) (k j)
          rw [bkbPermPi_apply]
          exact h
    _ = _ := by simp

/-- **Boundary-condition comparison (Fourier form), CP-19.10.** For every `d`, `L` and `β`, the
per-site hard-sphere log-partition functions of the free-boundary box `{0, …, L}^d` (sine spectrum
`g_box`) and of the periodic torus `(ℤ/(L+1))^d` (spectrum `g_L`) differ by at most
`|β| d π / (2 (L + 2))`. -/
theorem berlinKac_box_torus_freeEnergy_sub_le (d L : ℕ) (β : ℝ) :
    |(Real.log (berlinKacHardPartition
          (fun k : Fin d → Fin (L + 1) => -(β * berlinKacBoxGap d L k))) +
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) -
      (Real.log (berlinKacHardPartition
          (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ)| ≤
      |β| * d * π / (2 * ((L : ℝ) + 2)) := by
  have : Nonempty (Fin d → Fin (L + 1)) := ⟨fun _ => 0⟩
  set N : ℝ := (Fintype.card (Fin d → Fin (L + 1)) : ℝ) with hN
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set c : ℝ := |β| * ((d : ℝ) * (π / ((L : ℝ) + 2))) with hc
  set e := bkbPermPi d L
  have hpt : ∀ k, |-(β * berlinKacBoxGap d L k) - -(β * berlinKacTorusGap d L (e k))| ≤ c := by
    intro k
    rw [show -(β * berlinKacBoxGap d L k) - -(β * berlinKacTorusGap d L (e k)) =
      -(β * (berlinKacBoxGap d L k - berlinKacTorusGap d L (e k))) by ring, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (bkb_gap_bound d k) (abs_nonneg β)
  have hre := bkb_hard_reindex e (fun k => -(β * berlinKacTorusGap d L k))
  have h1 : berlinKacHardPartition (fun k : Fin d → Fin (L + 1) => -(β * berlinKacBoxGap d L k)) ≤
      Real.exp (N / 2 * c) *
        berlinKacHardPartition (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k)) := by
    rw [← hre, ← bkb_hard_shift]
    exact bkb_hard_mono fun k => by linarith [(abs_le.mp (hpt k)).2]
  have h2 : berlinKacHardPartition (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k)) ≤
      Real.exp (N / 2 * c) *
        berlinKacHardPartition (fun k : Fin d → Fin (L + 1) => -(β * berlinKacBoxGap d L k)) := by
    rw [← hre, ← bkb_hard_shift]
    exact bkb_hard_mono fun k => by linarith [(abs_le.mp (hpt k)).1]
  have hB := bkb_hard_pos (fun k : Fin d → Fin (L + 1) => -(β * berlinKacBoxGap d L k))
  have hT := bkb_hard_pos (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))
  have l1 := Real.log_le_log hB h1
  have l2 := Real.log_le_log hT h2
  rw [Real.log_mul (Real.exp_pos _).ne' hT.ne', Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' hB.ne', Real.log_exp] at l2
  rw [← sub_div, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  have hval : |β| * d * π / (2 * ((L : ℝ) + 2)) * N = N / 2 * c := by
    rw [hc]; field_simp
  rw [hval, abs_le]
  constructor <;> linarith

end Compare

section Sine

variable {L : ℕ}

/-- Angle `π (k + 1)/(L + 2)` of the one-dimensional sine mode `k ∈ {0, …, L}`. -/
private noncomputable def bkbAng (L : ℕ) (k : Fin (L + 1)) : ℝ :=
  π * ((k.val : ℝ) + 1) / ((L : ℝ) + 2)

private lemma bkbAng_pos (k : Fin (L + 1)) : 0 < bkbAng L k := by
  unfold bkbAng; have := pi_pos; positivity

private lemma bkbAng_lt_pi (k : Fin (L + 1)) : bkbAng L k < π := by
  unfold bkbAng
  have hk : (k.val : ℝ) + 1 < (L : ℝ) + 2 := by
    have := k.isLt
    exact_mod_cast (by omega : k.val + 1 < L + 2)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [pi_pos]

/-- Unnormalised sine mode `a ↦ sin ((a + 1) θₖ)`. -/
private noncomputable def bkbVec (L : ℕ) (k : Fin (L + 1)) (a : Fin (L + 1)) : ℝ :=
  Real.sin (((a.val : ℝ) + 1) * bkbAng L k)

/-- Adjacency matrix of the path `0 — 1 — ⋯ — L`. -/
private def bkbPath (L : ℕ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  Matrix.of fun a b => (if a.val + 1 = b.val then 1 else 0) + (if b.val + 1 = a.val then 1 else 0)

private lemma bkbPath_apply (a b : Fin (L + 1)) :
    bkbPath L a b = (if a.val + 1 = b.val then 1 else 0) + (if b.val + 1 = a.val then 1 else 0) :=
  rfl

private lemma bkb_sum_up (f : ℕ → ℝ) (a : ℕ) :
    ∑ b : Fin (L + 1), (if a + 1 = b.val then (1 : ℝ) else 0) * f b.val =
      if a + 1 < L + 1 then f (a + 1) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun b => (if a + 1 = b then (1 : ℝ) else 0) * f b) (L + 1)]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

private lemma bkb_sum_down (f : ℕ → ℝ) (a : ℕ) (ha : a ≤ L + 1) :
    ∑ b : Fin (L + 1), (if b.val + 1 = a then (1 : ℝ) else 0) * f b.val =
      if a = 0 then 0 else f (a - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun b => (if b + 1 = a then (1 : ℝ) else 0) * f b) (L + 1)]
  rcases a with _ | a
  · simp
  · simp only [Nat.add_right_cancel_iff, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range, show a < L + 1 by omega]

private lemma bkb_eigen (k : Fin (L + 1)) :
    bkbPath L *ᵥ bkbVec L k = (2 * Real.cos (bkbAng L k)) • bkbVec L k := by
  ext a
  set α := bkbAng L k with hα
  have ha := a.isLt
  have h1 := bkb_sum_up (L := L) (fun t : ℕ => Real.sin (((t : ℝ) + 1) * α)) a.val
  have h2 := bkb_sum_down (L := L) (fun t : ℕ => Real.sin (((t : ℝ) + 1) * α)) a.val (by omega)
  have h1' : ∑ b : Fin (L + 1), (if a.val + 1 = b.val then (1 : ℝ) else 0) * bkbVec L k b =
      if a.val + 1 < L + 1 then Real.sin ((((a.val + 1 : ℕ) : ℝ) + 1) * α) else 0 := h1
  have h2' : ∑ b : Fin (L + 1), (if b.val + 1 = a.val then (1 : ℝ) else 0) * bkbVec L k b =
      if a.val = 0 then 0 else Real.sin ((((a.val - 1 : ℕ) : ℝ) + 1) * α) := h2
  have hva : bkbVec L k a = Real.sin (((a.val : ℝ) + 1) * α) := rfl
  simp only [Matrix.mulVec, dotProduct, bkbPath_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib]
  rw [h1', h2', hva]
  have hup : (if a.val + 1 < L + 1 then Real.sin ((((a.val + 1 : ℕ) : ℝ) + 1) * α) else 0) =
      Real.sin (((a.val : ℝ) + 2) * α) := by
    split_ifs with h
    · congr 1; push_cast; ring
    · have haL : a.val = L := by omega
      rw [haL, hα]
      unfold bkbAng
      rw [show ((L : ℝ) + 2) * (π * ((k.val : ℝ) + 1) / ((L : ℝ) + 2)) =
        ((k.val + 1 : ℕ) : ℝ) * π by push_cast; field_simp]
      exact (Real.sin_nat_mul_pi _).symm
  have hdown : (if a.val = 0 then 0 else Real.sin ((((a.val - 1 : ℕ) : ℝ) + 1) * α)) =
      Real.sin ((a.val : ℝ) * α) := by
    split_ifs with h
    · rw [h]; simp
    · rw [Nat.cast_sub (by omega)]; congr 1; push_cast; ring
  rw [hup, hdown]
  have e1 : (a.val : ℝ) * α = ((a.val : ℝ) + 1) * α - α := by ring
  have e2 : ((a.val : ℝ) + 2) * α = ((a.val : ℝ) + 1) * α + α := by ring
  rw [e1, e2, Real.sin_sub, Real.sin_add]
  ring

private lemma bkbPath_transpose : (bkbPath L)ᵀ = bkbPath L := by
  ext a b
  simp only [Matrix.transpose_apply, bkbPath_apply]
  ring

private lemma bkb_cos_injective {k l : Fin (L + 1)}
    (h : Real.cos (bkbAng L k) = Real.cos (bkbAng L l)) : k = l := by
  have hang := Real.injOn_cos ⟨(bkbAng_pos k).le, (bkbAng_lt_pi k).le⟩
    ⟨(bkbAng_pos l).le, (bkbAng_lt_pi l).le⟩ h
  unfold bkbAng at hang
  have hL : (0 : ℝ) < (L : ℝ) + 2 := by positivity
  rw [div_left_inj₀ hL.ne', mul_right_inj' pi_pos.ne', add_left_inj] at hang
  exact Fin.ext (by exact_mod_cast hang)

private lemma bkb_vec_orth {k l : Fin (L + 1)} (hkl : k ≠ l) :
    bkbVec L k ⬝ᵥ bkbVec L l = 0 := by
  have hsym : bkbVec L k ⬝ᵥ (bkbPath L *ᵥ bkbVec L l) =
      (bkbPath L *ᵥ bkbVec L k) ⬝ᵥ bkbVec L l := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, bkbPath_transpose]
  rw [bkb_eigen, bkb_eigen, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hsym
  have hne : 2 * Real.cos (bkbAng L l) - 2 * Real.cos (bkbAng L k) ≠ 0 := by
    intro h0
    exact hkl (bkb_cos_injective (by linarith)).symm
  have : (2 * Real.cos (bkbAng L l) - 2 * Real.cos (bkbAng L k)) *
      (bkbVec L k ⬝ᵥ bkbVec L l) = 0 := by rw [sub_mul]; linarith
  exact (mul_eq_zero.mp this).resolve_left hne

private lemma bkb_vec_norm_pos (k : Fin (L + 1)) : 0 < bkbVec L k ⬝ᵥ bkbVec L k := by
  have h0 : 0 < bkbVec L k 0 := by
    unfold bkbVec
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
    exact Real.sin_pos_of_pos_of_lt_pi (bkbAng_pos k) (bkbAng_lt_pi k)
  calc 0 < bkbVec L k 0 * bkbVec L k 0 := mul_pos h0 h0
    _ ≤ ∑ b, bkbVec L k b * bkbVec L k b :=
        Finset.single_le_sum (f := fun b => bkbVec L k b * bkbVec L k b)
          (fun b _ => mul_self_nonneg _) (Finset.mem_univ 0)

/-- Orthonormal sine basis of the path. -/
private noncomputable def bkbU (L : ℕ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  Matrix.of fun a k => bkbVec L k a / √(bkbVec L k ⬝ᵥ bkbVec L k)

private lemma bkbU_apply (a k : Fin (L + 1)) :
    bkbU L a k = bkbVec L k a / √(bkbVec L k ⬝ᵥ bkbVec L k) := rfl

private lemma bkb_sum_div (k l : Fin (L + 1)) (c c' : ℝ) :
    ∑ a, bkbVec L k a / c * (bkbVec L l a / c') = (bkbVec L k ⬝ᵥ bkbVec L l) / (c * c') := by
  rw [dotProduct, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by ring

private lemma bkbU_orth : (bkbU L)ᵀ * bkbU L = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, bkbU_apply]
  rw [bkb_sum_div]
  split_ifs with h
  · subst h
    rw [Real.mul_self_sqrt (bkb_vec_norm_pos k).le, div_self (bkb_vec_norm_pos k).ne']
  · rw [bkb_vec_orth h, zero_div]

private lemma bkbU_orth' : bkbU L * (bkbU L)ᵀ = 1 := mul_eq_one_comm.mp bkbU_orth

private lemma bkbPath_mul_U :
    bkbPath L * bkbU L = bkbU L * Matrix.diagonal (fun k => 2 * Real.cos (bkbAng L k)) := by
  ext a k
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  have h := congrFun (bkb_eigen (L := L) k) a
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp only [bkbU_apply]
  calc ∑ b, bkbPath L a b * (bkbVec L k b / √(bkbVec L k ⬝ᵥ bkbVec L k)) =
        (∑ b, bkbPath L a b * bkbVec L k b) / √(bkbVec L k ⬝ᵥ bkbVec L k) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by rw [h]; ring

private lemma bkb_entry_path (a b : Fin (L + 1)) :
    ∑ t, 2 * Real.cos (bkbAng L t) * (bkbU L a t * bkbU L b t) = bkbPath L a b := by
  have hspec : bkbPath L =
      bkbU L * Matrix.diagonal (fun k => 2 * Real.cos (bkbAng L k)) * (bkbU L)ᵀ := by
    calc bkbPath L = bkbPath L * (bkbU L * (bkbU L)ᵀ) := by rw [bkbU_orth', Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, bkbPath_mul_U]
  rw [hspec, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun t _ => by ring

private lemma bkb_entry_one (a b : Fin (L + 1)) :
    ∑ t, bkbU L a t * bkbU L b t = (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) a b := by
  rw [← bkbU_orth', Matrix.mul_apply]
  simp only [Matrix.transpose_apply]

end Sine

section BoxMatrix

variable {d L : ℕ}

/-- Product sine basis of the box. -/
private noncomputable def bkbUd (d L : ℕ) : Matrix (Fin d → Fin (L + 1)) (Fin d → Fin (L + 1)) ℝ :=
  Matrix.of fun x k => ∏ j, bkbU L (x j) (k j)

/-- Box eigenvalue `2 ∑ⱼ cos θ_{kⱼ}`. -/
private noncomputable def bkbMu (d L : ℕ) (k : Fin d → Fin (L + 1)) : ℝ :=
  ∑ j, 2 * Real.cos (bkbAng L (k j))

/-- Free-boundary nearest-neighbour matrix of the box. -/
private def bkbBoxNN (d L : ℕ) : Matrix (Fin d → Fin (L + 1)) (Fin d → Fin (L + 1)) ℝ :=
  Matrix.of fun x y => ∑ j, ((if (x j).val < L ∧ y = x + Pi.single j 1 then 1 else 0) +
    (if (y j).val < L ∧ x = y + Pi.single j 1 then 1 else 0))

private lemma bkbUd_apply (x k : Fin d → Fin (L + 1)) :
    bkbUd d L x k = ∏ j, bkbU L (x j) (k j) := rfl

private lemma bkbBoxNN_apply (x y : Fin d → Fin (L + 1)) :
    bkbBoxNN d L x y = ∑ j, ((if (x j).val < L ∧ y = x + Pi.single j 1 then 1 else 0) +
      (if (y j).val < L ∧ x = y + Pi.single j 1 then 1 else 0)) := rfl

private lemma bkb_step_iff (x y : Fin d → Fin (L + 1)) (j : Fin d) :
    ((x j).val < L ∧ y = x + Pi.single j 1) ↔
      ((x j).val + 1 = (y j).val ∧ ∀ i, ¬ i = j → x i = y i) := by
  have hval : (x j).val < L → ((x j + 1 : Fin (L + 1))).val = (x j).val + 1 := fun h => by
    rw [Fin.val_add]
    rcases L with _ | L
    · omega
    · rw [Fin.val_one, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.single_eq_same]; exact (hval h).symm
    · simp [Pi.single_eq_of_ne hi]
  · rintro ⟨h1, h2⟩
    have hL : (x j).val < L := by have := (y j).isLt; omega
    refine ⟨hL, funext fun i => ?_⟩
    by_cases hi : i = j
    · subst hi
      apply Fin.ext
      simp only [Pi.add_apply, Pi.single_eq_same]
      rw [hval hL]; omega
    · simp [Pi.single_eq_of_ne hi, h2 i hi]

private lemma bkb_prod_ite (x y : Fin d → Fin (L + 1)) (j : Fin d) :
    ∏ i, (if i = j then bkbPath L (x i) (y i)
      else (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (x i) (y i)) =
      (if (x j).val < L ∧ y = x + Pi.single j 1 then 1 else 0) +
        (if (y j).val < L ∧ x = y + Pi.single j 1 then 1 else 0) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
  have hrest : ∏ i ∈ Finset.univ.erase j, (if i = j then bkbPath L (x i) (y i)
      else (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (x i) (y i)) =
      if ∀ i, ¬ i = j → x i = y i then 1 else 0 := by
    rw [Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi))]
    simp only [Matrix.one_apply]
    rw [Finset.prod_boole]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
  rw [hrest]
  simp only [bkb_step_iff x y j, bkb_step_iff y x j, bkbPath_apply]
  by_cases hr : ∀ i, ¬ i = j → x i = y i
  · have hr' : ∀ i, ¬ i = j → y i = x i := fun i hi => (hr i hi).symm
    simp only [and_iff_left hr, and_iff_left hr', ite_eq_left hr, mul_one]
  · have hr' : ¬ ∀ i, ¬ i = j → y i = x i := fun h => hr fun i hi => (h i hi).symm
    rw [ite_eq_right hr, mul_zero,
      ite_eq_right (show ¬((x j).val + 1 = (y j).val ∧ ∀ i, ¬ i = j → x i = y i) from fun h => hr h.2),
      ite_eq_right (show ¬((y j).val + 1 = (x j).val ∧ ∀ i, ¬ i = j → y i = x i) from fun h => hr' h.2)]
    norm_num

private lemma bkbUd_orth : (bkbUd d L)ᵀ * bkbUd d L = 1 := by
  ext k l
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, bkbUd_apply]
  simp_rw [← Finset.prod_mul_distrib]
  have h := Fintype.prod_sum (fun (j : Fin d) (a : Fin (L + 1)) => bkbU L a (k j) * bkbU L a (l j))
  rw [← h]
  have h1 : ∀ k' l' : Fin (L + 1), ∑ a, bkbU L a k' * bkbU L a l' =
      if k' = l' then 1 else 0 := by
    intro k' l'
    have := congrFun (congrFun (bkbU_orth (L := L)) k') l'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa only [Matrix.transpose_apply] using this
  simp only [h1, Fintype.prod_boole, Matrix.one_apply, funext_iff]
  convert rfl

private lemma bkbBoxNN_eq :
    bkbBoxNN d L = bkbUd d L * Matrix.diagonal (bkbMu d L) * (bkbUd d L)ᵀ := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, bkbUd_apply, bkbMu]
  have hterm : ∀ k : Fin d → Fin (L + 1),
      (∏ j, bkbU L (x j) (k j)) * (∑ j, 2 * Real.cos (bkbAng L (k j))) *
        (∏ j, bkbU L (y j) (k j)) =
      ∑ j, ∏ i, ((if i = j then 2 * Real.cos (bkbAng L (k i)) else 1) *
        (bkbU L (x i) (k i) * bkbU L (y i) (k i))) := by
    intro k
    simp_rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_comm]
  rw [bkbBoxNN_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← bkb_prod_ite x y j]
  have h := Fintype.prod_sum (fun (i : Fin d) (t : Fin (L + 1)) =>
    (if i = j then 2 * Real.cos (bkbAng L t) else 1) * (bkbU L (x i) t * bkbU L (y i) t))
  rw [← h]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · exact (bkb_entry_path _ _).symm
  · simp only [one_mul]; exact (bkb_entry_one _ _).symm

private lemma bkb_quad_box (ω : (Fin d → Fin (L + 1)) → ℝ) :
    ω ⬝ᵥ (bkbBoxNN d L *ᵥ ω) =
      2 * ∑ x, ∑ j, if (x j).val < L then ω x * ω (x + Pi.single j 1) else 0 := by
  have hfirst : ∀ x j, ∑ y, (if (x j).val < L ∧ y = x + Pi.single j 1 then ω x * ω y else 0) =
      if (x j).val < L then ω x * ω (x + Pi.single j 1) else 0 := by
    intro x j
    by_cases h : (x j).val < L <;> simp [h]
  have hexp : ω ⬝ᵥ (bkbBoxNN d L *ᵥ ω) = ∑ x, ∑ y, ∑ j,
      ((if (x j).val < L ∧ y = x + Pi.single j 1 then ω x * ω y else 0) +
        (if (y j).val < L ∧ x = y + Pi.single j 1 then ω y * ω x else 0)) := by
    simp only [dotProduct, Matrix.mulVec, bkbBoxNN_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hexp]
  simp only [Finset.sum_add_distrib]
  have hA : ∑ x, ∑ y, ∑ j, (if (x j).val < L ∧ y = x + Pi.single j 1 then ω x * ω y else 0) =
      ∑ x, ∑ j, if (x j).val < L then ω x * ω (x + Pi.single j 1) else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hfirst x j
  have hB : ∑ x, ∑ y, ∑ j, (if (y j).val < L ∧ x = y + Pi.single j 1 then ω y * ω x else 0) =
      ∑ x, ∑ y, ∑ j, (if (x j).val < L ∧ y = x + Pi.single j 1 then ω x * ω y else 0) :=
    Finset.sum_comm
  rw [hB, hA]; ring

end BoxMatrix

section BoxRealSpace

/-- **Real-space free-boundary partition identity, CP-19.11.** On the box `{0, …, L}^d` with
free boundary conditions, the hard spherical-constraint integral of the nearest-neighbour
coupling `N β ∑_{⟨xy⟩ ⊂ box} ωₓ ω_y` equals `exp (N β d)` times the diagonal integral with
couplings `-2β g_box(k)` (sine-basis diagonalisation). -/
theorem berlinKac_box_nn_partition_eq (d L : ℕ) (β : ℝ) :
    berlinKacBoxNNPartition d L β =
      Real.exp ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β * d) *
        berlinKacHardPartition
          (fun k : Fin d → Fin (L + 1) => -(2 * β * berlinKacBoxGap d L k)) := by
  have : Nonempty (Fin d → Fin (L + 1)) := ⟨fun _ => 0⟩
  set U := bkbUd d L with hU
  set D := Matrix.diagonal (fun k => β * bkbMu d L k) with hDdef
  have hK := bkbBoxNN_eq (d := d) (L := L)
  have hUtU := bkbUd_orth (d := d) (L := L)
  have hKt : (bkbBoxNN d L)ᵀ = bkbBoxNN d L := by
    rw [hK]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hA : (β • bkbBoxNN d L).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_eq_transpose_of_trivial, hKt, star_trivial]
  have hD : D.IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext k; simp
  have hdet : U.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hUtU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, h0, mul_zero] at this
    exact zero_ne_one this
  have hmul : (β • bkbBoxNN d L) * U = U * D := by
    rw [hK, Matrix.smul_mul, Matrix.mul_assoc (bkbUd d L * Matrix.diagonal (bkbMu d L)), hUtU,
      Matrix.mul_one]
    ext x k
    simp [hDdef, Matrix.mul_diagonal]
    ring
  have hcp := Matrix.charpoly_eq_of_mul_eq_mul hdet hmul
  have hev := (hA.eigenvalues_eq_eigenvalues_iff hD).2 hcp
  have hAint := berlinKacHard_matrix_eq _ hA
  have hDint := berlinKacHard_matrix_eq _ hD
  rw [← hev, ← hAint] at hDint
  have hDq : ∀ ω : sphere (0 : EuclideanSpace ℝ (Fin d → Fin (L + 1))) 1,
      WithLp.ofLp (ω : EuclideanSpace ℝ _) ⬝ᵥ (D *ᵥ WithLp.ofLp (ω : EuclideanSpace ℝ _)) =
      berlinKacQuad (fun k => β * bkbMu d L k) ω := by
    intro ω
    simp [hDdef, dotProduct, Matrix.mulVec_diagonal, berlinKacQuad, sq, mul_left_comm]
  unfold berlinKacBoxNNPartition
  calc _ = ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d → Fin (L + 1))) 1,
          Real.exp ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            (WithLp.ofLp (ω : EuclideanSpace ℝ _) ⬝ᵥ
              ((β • bkbBoxNN d L) *ᵥ WithLp.ofLp (ω : EuclideanSpace ℝ _))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d → Fin (L + 1)))).toSphere := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only
        rw [Matrix.smul_mulVec, dotProduct_smul, bkb_quad_box, smul_eq_mul]
        congr 1; ring
    _ = berlinKacHardPartition (fun k => β * bkbMu d L k) := by
        rw [← hDint]
        unfold berlinKacHardPartition
        exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [hDq])
    _ = berlinKacHardPartition (fun k : Fin d → Fin (L + 1) =>
          2 * β * d + -(2 * β * berlinKacBoxGap d L k)) := by
        congr 1; funext k
        unfold bkbMu berlinKacBoxGap bkbAng
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum]
        ring
    _ = _ := by rw [bkb_hard_shift]; congr 2; ring

/-- **Free versus periodic boundary conditions, real space, CP-19.13.** For every `d`, `L` and
`β`, the per-site log-partition functions of the real-space nearest-neighbour spherical model on
the box `{0, …, L}^d` with free boundary conditions and on the torus `(ℤ/(L+1))^d` differ by at
most `|β| d π / (L + 2)`. -/
theorem berlinKac_box_torus_nn_freeEnergy_sub_le (d L : ℕ) (β : ℝ) :
    |(Real.log (berlinKacBoxNNPartition d L β) +
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) -
      (Real.log (berlinKacTorusNNPartition d L β) +
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ)| ≤
      |β| * d * π / ((L : ℝ) + 2) := by
  have : Nonempty (Fin d → Fin (L + 1)) := ⟨fun _ => 0⟩
  have h := berlinKac_box_torus_freeEnergy_sub_le d L (2 * β)
  have hN : (Fintype.card (Fin d → Fin (L + 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [berlinKac_box_nn_partition_eq, berlinKac_torus_nn_partition_eq,
    Real.log_mul (Real.exp_pos _).ne' (bkb_hard_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (bkb_hard_pos _).ne', Real.log_exp]
  rw [show |β| * d * π / ((L : ℝ) + 2) = |2 * β| * d * π / (2 * ((L : ℝ) + 2)) by
    rw [abs_mul, abs_two, show 2 * |β| * d * π = 2 * (|β| * d * π) by ring,
      mul_div_mul_left _ _ (two_ne_zero' ℝ)]]
  refine (congrArg abs ?_).trans_le h
  rw [div_sub_div_same, div_sub_div_same]
  congr 1
  ring

end BoxRealSpace


section BoxLimits

private lemma bkb_tendsto_zero (C : ℝ) :
    Tendsto (fun L : ℕ => C / ((L : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

/-- **Free-boundary box limit (Fourier form), CP-19.9.** For `d ≥ 1` and `β > 0` the per-site
hard-sphere log-partition function with the free-boundary box spectrum `g_box` on `{0, …, L}^d`
tends to `ψ_d(β)/2 + log (2π/β)/2`, the same limit as on the periodic torus (CP-19.1). -/
theorem berlinKac_box_freeEnergy_limit_formula (d : ℕ) (hd : 1 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacBoxGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacVariationalFreeEnergy d β / 2 + Real.log (2 * π / β) / 2)) := by
  have hT := berlinKac_torus_freeEnergy_limit_formula d hd β hβ
  have hb : Tendsto (fun L : ℕ => |β| * d * π / (2 * ((L : ℝ) + 2))) atTop (𝓝 0) := by
    have h := bkb_tendsto_zero (|β| * d * π / 2)
    refine h.congr' (Eventually.of_forall fun L => ?_)
    simp only
    rw [div_div, mul_comm 2 ((L : ℝ) + 2)]
  have hdiff := squeeze_zero_norm (fun L => by
    rw [Real.norm_eq_abs]; exact berlinKac_box_torus_freeEnergy_sub_le d L β) hb
  have h := hT.add hdiff
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun L => by simp only; ring)

/-- **Real-space free-boundary limit, CP-19.12.** For `d ≥ 1` and `β > 0` the per-site
log-partition function of the real-space nearest-neighbour spherical model on the box
`{0, …, L}^d` with free boundary conditions tends to `β d + ψ_d(2β)/2 + log (2π/(2β))/2`, the
torus value (CP-19.2): the free energy does not depend on the boundary condition. -/
theorem berlinKac_box_nn_freeEnergy_limit_formula (d : ℕ) (hd : 1 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacBoxNNPartition d L β) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (β * d + (berlinKacVariationalFreeEnergy d (2 * β) / 2 +
        Real.log (2 * π / (2 * β)) / 2))) := by
  have h := (berlinKac_box_freeEnergy_limit_formula d hd (2 * β) (by positivity)).const_add
    (β * d)
  refine h.congr' (Eventually.of_forall fun L => ?_)
  have : Nonempty (Fin d → Fin (L + 1)) := ⟨fun _ => 0⟩
  have hN : (Fintype.card (Fin d → Fin (L + 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only
  rw [berlinKac_box_nn_partition_eq, Real.log_mul (Real.exp_pos _).ne' (bkb_hard_pos _).ne',
    Real.log_exp]
  field_simp
  ring

/-- **Phase transition iff `d > 2` with free boundary conditions, CP-19.14.** For `d ≥ 1`, any
function that is the free-boundary thermodynamic limit of the real-space nearest-neighbour model
at every `β > 0` is real-analytic on `(0, ∞)` iff `d ≤ 2`. -/
theorem berlinKac_box_nn_physicalFreeEnergy_analytic_iff (d : ℕ) (hd : 1 ≤ d) (F : ℝ → ℝ)
    (hF : ∀ β : ℝ, 0 < β → Tendsto (fun L : ℕ =>
        (Real.log (berlinKacBoxNNPartition d L β) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 (F β))) :
    (∀ β : ℝ, 0 < β → AnalyticAt ℝ F β) ↔ d ≤ 2 := by
  refine berlinKac_nn_physicalFreeEnergy_analytic_iff d hd F fun β hβ => ?_
  have hdiff := squeeze_zero_norm (fun L => by
    rw [Real.norm_eq_abs]; exact berlinKac_box_torus_nn_freeEnergy_sub_le d L β)
    (bkb_tendsto_zero (|β| * d * π))
  have h := (hF β hβ).sub hdiff
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun L => by simp only; ring)

end BoxLimits

end Coelestis.CriticalPhenomena
