import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# MF-18 · McWeeny purification

For a finite complex Hermitian density matrix in an orthonormal basis, the
unconstrained cubic iteration evolves each occupation in a fixed eigenbasis.
On either side of half occupation it converges to the corresponding zero or
one occupation, and half occupation is fixed. The spectral limit is an
orthogonal projector when the input has no half occupation. No trace or
electron-count constraint is imposed. The scalar proof uses a geometric
bound below one half and reflection about one half for the upper interval.
-/

set_option autoImplicit false

namespace Coelestis.MeanField

open Filter Matrix
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unconstrained cubic update for a finite density matrix. -/
def mcweenyStep (D : Matrix ι ι ℂ) : Matrix ι ι ℂ := 3 * D ^ 2 - 2 * D ^ 3

/-- The density matrix after `n` updates. -/
def mcweenyIter : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ
  | 0, D => D
  | n + 1, D => mcweenyStep (mcweenyIter n D)

/-- The spectral projector onto occupations strictly greater than one half. -/
noncomputable def mcweenyProjector {D : Matrix ι ι ℂ} (hHerm : D.IsHermitian) :
    Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ _ hHerm.eigenvectorUnitary
    (diagonal fun i => if 1 / 2 < hHerm.eigenvalues i then (1 : ℂ) else 0)

private def scalarStep (x : ℝ) : ℝ := 3 * x ^ 2 - 2 * x ^ 3

private def scalarIter : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => scalarStep (scalarIter n x)

private theorem scalar_below_half {x : ℝ} (hx : 0 ≤ x) (hhalf : x < 1 / 2) :
    Tendsto (fun n => scalarIter n x) atTop (𝓝 0) := by
  let q : ℝ := x * (3 - 2 * x)
  have hq : 0 ≤ q := mul_nonneg hx (by linarith)
  have hq1 : q < 1 := by
    dsimp [q]
    nlinarith [mul_pos (show 0 < 1 - x by linarith) (show 0 < 1 - 2 * x by linarith)]
  have hb (n : ℕ) : 0 ≤ scalarIter n x ∧ scalarIter n x ≤ x * q ^ n := by
    induction n with
    | zero => simpa [scalarIter] using hx
    | succ n ih =>
        let y := scalarIter n x
        have hy : 0 ≤ y := ih.1
        have hyx : y ≤ x := ih.2.trans (by
          simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq1.le (n := n)) hx)
        have hq_y : y * (3 - 2 * y) ≤ q := by
          dsimp [q]
          nlinarith [mul_nonneg (sub_nonneg.mpr hyx)
            (show 0 ≤ 3 - 2 * (x + y) by linarith)]
        change 0 ≤ scalarStep y ∧ scalarStep y ≤ x * q ^ (n + 1)
        have step : scalarStep y = y * (y * (3 - 2 * y)) := by unfold scalarStep; ring
        rw [step]
        exact ⟨mul_nonneg hy (mul_nonneg hy (by linarith)),
          (mul_le_mul_of_nonneg_left hq_y hy).trans (by
            rw [pow_succ, ← mul_assoc x]
            exact mul_le_mul_of_nonneg_right ih.2 hq)⟩
  have hlim : Tendsto (fun n : ℕ => x * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖q‖ < 1 by rwa [Real.norm_of_nonneg hq])).const_mul x
  exact tendsto_const_nhds.squeeze hlim (fun n => (hb n).1) (fun n => (hb n).2)

private theorem scalar_reflection (n : ℕ) (x : ℝ) :
    scalarIter n (1 - x) = 1 - scalarIter n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [scalarIter, ih, scalarStep]
      ring

private theorem scalar_above_half {x : ℝ} (hhalf : 1 / 2 < x) (hx : x ≤ 1) :
    Tendsto (fun n => scalarIter n x) atTop (𝓝 1) := by
  have h := Tendsto.const_sub 1 (scalar_below_half
    (x := 1 - x) (by linarith) (by linarith))
  simpa only [scalar_reflection, sub_sub_cancel, sub_zero] using h

private theorem mcweenyIter_diagonal (U : unitary (Matrix ι ι ℂ)) (e : ι → ℝ) (n : ℕ) :
    mcweenyIter n (Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => (e i : ℂ))) =
      Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => (scalarIter n (e i) : ℂ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let f := ((Unitary.conjStarAlgAut ℂ _ U).toAlgEquiv.toAlgHom.toRingHom).comp
        (diagonalRingHom ι ℂ)
      let a : ι → ℂ := fun i => (scalarIter n (e i) : ℂ)
      change mcweenyStep (mcweenyIter n _) = f _
      rw [ih]
      change 3 * (f a) ^ 2 - 2 * (f a) ^ 3 = f _
      rw [← map_pow, ← map_pow, ← map_ofNat f 3, ← map_ofNat f 2, ← map_mul,
        ← map_mul, ← map_sub]
      congr 1
      funext i
      push_cast [scalarIter, scalarStep]
      rfl

/-- In the finite matrix norm topology, the iterates converge to the
orthogonal projector onto occupations above one half. -/
theorem mcweeny_tendsto_projector {D : Matrix ι ι ℂ} (hHerm : D.IsHermitian)
    (hUnit : ∀ i, hHerm.eigenvalues i ∈ Set.Icc (0 : ℝ) 1)
    (hGap : ∀ i, hHerm.eigenvalues i ≠ 1 / 2) :
    Tendsto (fun n => mcweenyIter n D) atTop (𝓝 (mcweenyProjector hHerm)) ∧
      (mcweenyProjector hHerm).IsHermitian ∧
      mcweenyProjector hHerm * mcweenyProjector hHerm = mcweenyProjector hHerm := by
  let p : ι → ℂ := fun i => if 1 / 2 < hHerm.eigenvalues i then 1 else 0
  let U := hHerm.eigenvectorUnitary
  let A := Unitary.conjStarAlgAut ℂ _ U
  change Tendsto _ _ (𝓝 (A (diagonal p))) ∧
    (A (diagonal p)).IsHermitian ∧ A (diagonal p) * A (diagonal p) = A (diagonal p)
  refine ⟨?_, ?_, ?_⟩
  · have he (i : ι) :
        Tendsto (fun n => (scalarIter n (hHerm.eigenvalues i) : ℂ)) atTop (𝓝 (p i)) := by
      rcases lt_or_gt_of_ne (hGap i) with hlo | hhi
      · have hp : p i = 0 := ite_eq_right (not_lt_of_ge hlo.le)
        rw [hp]
        simpa only [Complex.ofReal_zero] using (scalar_below_half (hUnit i).1 hlo).ofReal
      · have hp : p i = 1 := ite_eq_left hhi
        rw [hp]
        simpa only [Complex.ofReal_one] using (scalar_above_half hhi (hUnit i).2).ofReal
    have hePi := tendsto_pi_nhds.mpr he
    have hA : Continuous (fun x : ι → ℂ => A (diagonal x)) := by
      change Continuous (fun x : ι → ℂ => (U : Matrix ι ι ℂ) * diagonal x * (star U : Matrix ι ι ℂ))
      fun_prop
    have ha := (hA.tendsto p).comp hePi
    convert ha using 1
    funext n
    conv_lhs => rw [hHerm.spectral_theorem]
    exact mcweenyIter_diagonal U hHerm.eigenvalues n
  · change star (A (diagonal p)) = A (diagonal p)
    rw [← map_star A]
    congr 1
    change (diagonal p)ᴴ = diagonal p
    rw [diagonal_conjTranspose]
    apply congrArg diagonal
    funext i
    change star (p i) = p i
    by_cases hi : 1 / 2 < hHerm.eigenvalues i
    · rw [show p i = 1 from ite_eq_left hi, star_one]
    · rw [show p i = 0 from ite_eq_right hi, star_zero]
  · rw [← map_mul A, diagonal_mul_diagonal]
    exact congrArg A (congrArg diagonal (funext fun i => by
      change p i * p i = p i
      by_cases hi : 1 / 2 < hHerm.eigenvalues i
      · rw [show p i = 1 from ite_eq_left hi, one_mul]
      · rw [show p i = 0 from ite_eq_right hi, zero_mul]))

/-- A mode with occupation one half keeps that eigenvalue through every update. -/
theorem mcweeny_half_mode (D : Matrix ι ι ℂ) (v : ι → ℂ)
    (hHalf : D *ᵥ v = (1 / 2 : ℂ) • v) (n : ℕ) :
    mcweenyIter n D *ᵥ v = (1 / 2 : ℂ) • v := by
  induction n with
  | zero => exact hHalf
  | succ n ih =>
      let B := mcweenyIter n D
      change mcweenyStep B *ᵥ v = _
      have hpow (k : ℕ) : B ^ k *ᵥ v = (1 / 2 : ℂ) ^ k • v := by
        induction k with
        | zero => simp
        | succ k hk => rw [pow_succ, ← mulVec_mulVec, ih, mulVec_smul, hk, smul_smul,
            mul_comm (1 / 2 : ℂ), ← pow_succ]
      unfold mcweenyStep
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hpow, hpow,
        ofNat_mulVec, ofNat_mulVec, smul_smul, smul_smul, ← sub_smul]
      norm_num

end Coelestis.MeanField
