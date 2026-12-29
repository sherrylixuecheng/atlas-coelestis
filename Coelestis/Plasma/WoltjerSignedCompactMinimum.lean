import Coelestis.Plasma.WoltjerHilbertRigidity

/-!
# Signed Woltjer minima and compactness of minimizing sequences (PL-12)

For a compact symmetric inverse-curl operator on a real Hilbert space,
a feasible nonzero helicity selects the upper Rayleigh edge of either
the operator or its negative. This edge is derived from the feasible
field and the boundedness of the operator. The sharp energy is attained
and its equality fields have the corresponding signed eigenvalue.
Every sequence at that helicity whose squared norms approach the sharp
energy has a strongly convergent subsequence with an attaining limit.
For use on a bounded domain, the Hilbert space, the compressed
Biot–Savart inverse, and its relation to physical helicity and curl must
be established with the appropriate boundary and flux conditions.

References: L. Woltjer, PNAS 44, 489–491 (1958), doi:10.1073/pnas.44.6.489;
J. Cantarella et al., J. Math. Phys. 41, 5615–5641 (2000), doi:10.1063/1.533429.
Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Coelestis.Plasma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Rayleigh supremum on the unit sphere, with sign selected by helicity. -/
noncomputable def woltjerSignedRayleighEdge (K : H →L[ℝ] H) (h : ℝ) : ℝ :=
  let s : ℝ := if h < 0 then -1 else 1
  sSup (range fun x : {x : H // ‖x‖ = 1} => ⟪(s • K) (x : H), (x : H)⟫)

private theorem unit_rescale (J : H →L[ℝ] H) {x : H} (hx : x ≠ 0) :
    let y := ‖x‖⁻¹ • x
    ‖y‖ = 1 ∧ ⟪J y, y⟫ * ‖x‖ ^ 2 = ⟪J x, x⟫ := by
  dsimp only
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  · rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp [hp.ne'] <;> ring

private theorem operator_rayleigh_edge (J : H →L[ℝ] H)
    (hPos : ∃ x, 0 < ⟪J x, x⟫) :
    let L := sSup (range fun x : {x : H // ‖x‖ = 1} => ⟪J (x : H), (x : H)⟫)
    0 < L ∧ (∀ x, ⟪J x, x⟫ ≤ L * ‖x‖ ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ∃ x, ‖x‖ = 1 ∧ L - ε < ⟪J x, x⟫) := by
  let S := range fun x : {x : H // ‖x‖ = 1} => ⟪J (x : H), (x : H)⟫
  let L := sSup S
  have hBdd : BddAbove S := by
    refine ⟨‖J‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx := x.property
    calc
      _ ≤ ‖J (x : H)‖ * ‖(x : H)‖ := real_inner_le_norm _ _
      _ ≤ ‖J‖ := by simpa [hx] using J.le_opNorm (x : H)
  obtain ⟨x, hx⟩ := hPos
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  let y := ‖x‖⁻¹ • x
  obtain ⟨hy, hyQ⟩ := unit_rescale J hx0
  have hyMem : ⟪J y, y⟫ ∈ S := ⟨⟨y, hy⟩, rfl⟩
  have hyPos : 0 < ⟪J y, y⟫ := by
    apply pos_of_mul_pos_left _ (sq_nonneg ‖x‖)
    rw [hyQ]
    exact hx
  change 0 < L ∧ (∀ x, ⟪J x, x⟫ ≤ L * ‖x‖ ^ 2) ∧ _
  refine ⟨hyPos.trans_le (le_csSup hBdd hyMem), ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · simp [hz]
    · let w := ‖z‖⁻¹ • z
      obtain ⟨hw, hwQ⟩ := unit_rescale J hz
      rw [← hwQ]
      exact mul_le_mul_of_nonneg_right (le_csSup hBdd ⟨⟨w, hw⟩, rfl⟩) (sq_nonneg _)
  · intro ε hε
    obtain ⟨r, ⟨z, hz⟩, hr⟩ := exists_lt_of_lt_csSup ⟨_, hyMem⟩
      (show L - ε < sSup S from sub_lt_self _ hε)
    exact ⟨z, z.property, by simpa only [hz] using hr⟩

private theorem signed_edge_data (K : H →L[ℝ] H) (h : ℝ) (hh : h ≠ 0)
    (hFeasible : ∃ x, ⟪K x, x⟫ = h) :
    let s : ℝ := if h < 0 then -1 else 1
    let J : H →L[ℝ] H := s • K
    let L := woltjerSignedRayleighEdge K h
    s * s = 1 ∧ s * h = |h| ∧ 0 < L ∧
      (∀ x, ⟪J x, x⟫ ≤ L * ‖x‖ ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ∃ x, ‖x‖ = 1 ∧ L - ε < ⟪J x, x⟫) := by
  let s : ℝ := if h < 0 then -1 else 1
  let J : H →L[ℝ] H := s • K
  have hs2 : s * s = 1 := by by_cases hlt : h < 0 <;> simp [s, hlt]
  have hsh : s * h = |h| := by
    by_cases hlt : h < 0
    · simp [s, hlt, abs_of_neg hlt]
    · simp [s, hlt, abs_of_nonneg (le_of_not_gt hlt)]
  obtain ⟨x, hx⟩ := hFeasible
  have hxPos : 0 < ⟪J x, x⟫ := by
    change 0 < ⟪s • K x, x⟫
    rw [real_inner_smul_left, hx, hsh]
    exact abs_pos.mpr hh
  exact ⟨hs2, hsh, operator_rayleigh_edge J ⟨x, hxPos⟩⟩

private theorem rayleigh_residual_le (J : H →L[ℝ] H)
    (hSym : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫) (L : ℝ)
    (hUpper : ∀ x, ⟪J x, x⟫ ≤ L * ‖x‖ ^ 2) (x : H) :
    let A : H →L[ℝ] H := L • ContinuousLinearMap.id ℝ H - J
    ‖A x‖ ^ 2 ≤ ‖A‖ * (L * ‖x‖ ^ 2 - ⟪J x, x⟫) := by
  let A : H →L[ℝ] H := L • ContinuousLinearMap.id ℝ H - J
  have hA (y : H) : A y = L • y - J y := rfl
  have hQ (y : H) : ⟪A y, y⟫ = L * ‖y‖ ^ 2 - ⟪J y, y⟫ := by
    rw [hA, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hNonneg (y : H) : 0 ≤ ⟪A y, y⟫ := by
    rw [hQ]
    exact sub_nonneg.mpr (hUpper y)
  have hSwap (y z : H) : ⟪A y, z⟫ = ⟪A z, y⟫ := by
    rw [hA, hA, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      hSym y z, real_inner_comm y (J z), real_inner_comm y z]
  have hPoly (t : ℝ) :
      0 ≤ ⟪A (A x), A x⟫ * (t * t) + (2 * ⟪A x, A x⟫) * t + ⟪A x, x⟫ := by
    have h := hNonneg (x + t • A x)
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hSwap (A x) x] at h
    convert h using 1 <;> ring
  have hDisc := discrim_le_zero hPoly
  have hCS : (‖A x‖ ^ 2) * (‖A x‖ ^ 2) ≤ ⟪A x, x⟫ * ⟪A (A x), A x⟫ := by
    rw [discrim, real_inner_self_eq_norm_sq] at hDisc
    nlinarith only [hDisc]
  have hOpNorm : ⟪A (A x), A x⟫ ≤ ‖A‖ * ‖A x‖ ^ 2 := by
    calc
      _ ≤ ‖A (A x)‖ * ‖A x‖ := real_inner_le_norm _ _
      _ ≤ _ := by
        rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
  change ‖A x‖ ^ 2 ≤ ‖A‖ * (L * ‖x‖ ^ 2 - ⟪J x, x⟫)
  rw [← hQ]
  by_cases hx : A x = 0
  · simpa [hx] using mul_nonneg (norm_nonneg A) (hNonneg x)
  · have ht := hCS.trans (mul_le_mul_of_nonneg_left hOpNorm (hNonneg x))
    have hc : 0 < ‖A x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    apply le_of_mul_le_mul_right _ hc
    calc
      _ ≤ ⟪A x, x⟫ * (‖A‖ * ‖A x‖ ^ 2) := ht
      _ = _ := by ring

/-- A feasible nonzero signed helicity has a sharp attained energy. Every
field at that helicity attains the bound exactly in the signed edge eigenspace. -/
theorem woltjer_compact_signed_helicity_minimum (K : H →L[ℝ] H) (hc : IsCompactOperator K)
    (hs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) (h : ℝ) (hh : h ≠ 0)
    (hFeasible : ∃ x, ⟪K x, x⟫ = h) :
    let L := woltjerSignedRayleighEdge K h
    let s : ℝ := if h < 0 then -1 else 1
    0 < L ∧
      (∃ x, ⟪K x, x⟫ = h ∧ ‖x‖ ^ 2 = |h| / L) ∧
      (∀ x, ⟪K x, x⟫ = h → |h| / L ≤ ‖x‖ ^ 2 ∧
        (‖x‖ ^ 2 = |h| / L ↔ K x = (s * L) • x)) := by
  let s : ℝ := if h < 0 then -1 else 1
  let J : H →L[ℝ] H := s • K
  let L := woltjerSignedRayleighEdge K h
  obtain ⟨hs2, hsh, hp, hub, hsharp⟩ := signed_edge_data K h hh hFeasible
  have hJ x y : ⟪J x, y⟫ = ⟪x, J y⟫ := by
    change ⟪s • K x, y⟫ = ⟪x, s • K y⟫
    rw [real_inner_smul_left, real_inner_smul_right, hs]
  have hBack (x : H) : s • J x = K x := by
    change s • (s • K x) = K x
    rw [smul_smul, hs2, one_smul]
  have hSigned (x : H) : ⟪J x, x⟫ = s * ⟪K x, x⟫ :=
    real_inner_smul_left _ _ _
  have hEigen (x : H) : J x = L • x ↔ K x = (s * L) • x := by
    constructor
    · intro hx
      rw [← hBack x, hx, smul_smul]
    · intro hx
      change s • K x = _
      rw [hx, smul_smul, ← mul_assoc, hs2, one_mul]
  change 0 < L ∧ _
  refine ⟨hp, ?_, ?_⟩
  · obtain ⟨x, _, hxHel, hxE, _⟩ := woltjer_compact_minimizer J (hc.smul s) hJ
      hp hub hsharp (abs_nonneg h)
    have hxHel' := congrArg (fun r : ℝ => s * r) ((hSigned x).symm.trans hxHel)
    rw [← mul_assoc, hs2, one_mul, ← hsh, ← mul_assoc, hs2, one_mul] at hxHel'
    exact ⟨x, hxHel', hxE⟩
  · intro x hx
    have hxS : ⟪J x, x⟫ = |h| := by rw [hSigned, hx, hsh]
    have hxB : |h| ≤ L * ‖x‖ ^ 2 := by rw [← hxS]; exact hub x
    have hxRay := woltjer_rayleigh_eq_iff J hJ L hub x
    rw [hxS] at hxRay
    refine ⟨(div_le_iff₀ hp).mpr (by simpa [mul_comm] using hxB), ?_⟩
    rw [← hEigen]
    constructor
    · intro he
      exact hxRay.mp (by rw [he, mul_comm L, div_mul_cancel₀ _ hp.ne'])
    · intro he
      rw [hxRay.mpr he, mul_comm L, mul_div_cancel_right₀ _ hp.ne']

/-- Fixed-helicity minimizing sequences have a strongly convergent
subsequence whose limit is an attaining field. -/
theorem woltjer_compact_signed_helicity_minimizing_subseq
    (K : H →L[ℝ] H) (hc : IsCompactOperator K)
    (hs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) (h : ℝ) (hh : h ≠ 0)
    (u : ℕ → H) (hHel : ∀ n, ⟪K (u n), u n⟫ = h)
    (hEnergy : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 (|h| / woltjerSignedRayleighEdge K h))) :
    ∃ x : H, ⟪K x, x⟫ = h ∧ ‖x‖ ^ 2 = |h| / woltjerSignedRayleighEdge K h ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (u ∘ k) atTop (𝓝 x) := by
  let s : ℝ := if h < 0 then -1 else 1
  let J : H →L[ℝ] H := s • K
  let L := woltjerSignedRayleighEdge K h
  let A : H →L[ℝ] H := L • ContinuousLinearMap.id ℝ H - J
  obtain ⟨_, hsh, hp, hub, _⟩ := signed_edge_data K h hh ⟨u 0, hHel 0⟩
  have hJ x y : ⟪J x, y⟫ = ⟪x, J y⟫ := by
    change ⟪s • K x, y⟫ = ⟪x, s • K y⟫
    rw [real_inner_smul_left, real_inner_smul_right, hs]
  have hSigned (n : ℕ) : ⟪J (u n), u n⟫ = |h| := by
    change ⟪s • K (u n), u n⟫ = _
    rw [real_inner_smul_left, hHel, hsh]
  have hDeficit : Tendsto (fun n => L * ‖u n‖ ^ 2 - |h|) atTop (𝓝 0) := by
    have hLimit : L * (|h| / L) - |h| = 0 := by
      rw [mul_comm L, div_mul_cancel₀ _ hp.ne', sub_self]
    have hEnergy' : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 (|h| / L)) := hEnergy
    rw [← hLimit]
    exact ((tendsto_const_nhds (x := L)).mul hEnergy').sub (tendsto_const_nhds (x := |h|))
  have hResidual (n : ℕ) : ‖A (u n)‖ ^ 2 ≤ ‖A‖ * (L * ‖u n‖ ^ 2 - |h|) := by
    rw [← hSigned n]
    exact rayleigh_residual_le J hJ L hub (u n)
  have hResidualSq : Tendsto (fun n => ‖A (u n)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hResidual
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := ‖A‖)).mul hDeficit)
  have hResidualZero : Tendsto (fun n => A (u n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp hResidualSq
  have hNorm : Tendsto (fun n => ‖u n‖) atTop (𝓝 (Real.sqrt (|h| / L))) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto (|h| / L)).comp hEnergy
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hNorm)
  have hJCompact : IsCompactOperator J := hc.smul s
  obtain ⟨C, hC, hJC⟩ := hJCompact.image_closedBall_subset_compact M
  have hIn (n : ℕ) : J (u n) ∈ C := by
    apply hJC
    refine ⟨u n, ?_, rfl⟩
    have hz := hM ‖u n‖ ⟨n, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg (u n))] using hz
  obtain ⟨z, _, k, hk, hkJ⟩ := hC.tendsto_subseq hIn
  let x := L⁻¹ • z
  have hkU : Tendsto (u ∘ k) atTop (𝓝 x) := by
    have hSum := (hResidualZero.comp hk.tendsto_atTop).add hkJ
    have hScale := (tendsto_const_nhds (x := L⁻¹)).smul hSum
    have hEq (n : ℕ) : L⁻¹ • (A (u (k n)) + J (u (k n))) = u (k n) := by
      change L⁻¹ • (L • u (k n) - J (u (k n)) + J (u (k n))) = _
      rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    have hScale' : Tendsto (fun n => L⁻¹ • (A (u (k n)) + J (u (k n)))) atTop (𝓝 x) := by
      simpa [x, Function.comp_def] using hScale
    change Tendsto (fun n => u (k n)) atTop (𝓝 x)
    simpa only [hEq] using hScale'
  have hxHel : ⟪K x, x⟫ = h := by
    have hLim := ((K.continuous.tendsto x).comp hkU).inner (𝕜 := ℝ) hkU
    apply tendsto_nhds_unique hLim
    convert (tendsto_const_nhds (x := h)) using 1
    funext n
    exact hHel (k n)
  have hxEnergy : ‖x‖ ^ 2 = |h| / L :=
    tendsto_nhds_unique (hkU.norm.pow 2) (hEnergy.comp hk.tendsto_atTop)
  exact ⟨x, hxHel, hxEnergy, k, hk, hkU⟩

end Coelestis.Plasma
