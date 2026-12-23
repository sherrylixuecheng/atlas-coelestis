import Coelestis.SolidElectronic.StarkLadderPropagator
import Coelestis.SolidElectronic.StarkBesselNormalization

/-!
# BS-17 · Exact spectrum of the closed Wannier–Stark ladder

In the proved Bessel basis, the natural domain consists of the ladder
coefficients for which multiplication by the energy sequence remains in
`ℓ²`. The graph is closed because its defining coordinate equations are
closed. Off the ladder the distance from the integer-spaced energies is
positive, so reciprocal coordinate multiplication gives the unique solution
and a uniform bound. At a ladder energy the corresponding coordinate cannot
be in the range of the shifted operator. The closed realization acts by
the prescribed pointwise tight-binding Hamiltonian in site coordinates.
-/

set_option autoImplicit false
open scoped ENNReal InnerProductSpace
open Complex

namespace Coelestis.SolidElectronic

/-- Natural domain of energy multiplication in ladder coordinates. -/
def StarkLadderDomain (E₀ Δ : ℝ) :=
  {c : StarkL2 // Memℓp (fun n : ℤ => (starkEnergy E₀ Δ n : ℂ) * c n) 2}

/-- The shifted diagonal operator on its natural domain. -/
noncomputable def starkLadderShift (E₀ Δ : ℝ) (ζ : ℂ) (c : StarkLadderDomain E₀ Δ) : StarkL2 :=
  (⟨_, c.property⟩ : StarkL2) - ζ • c.val

/-- The resolvent condition for the closed realization in ladder coordinates. -/
def StarkLadderResolvent (E₀ Δ : ℝ) (ζ : ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ y : StarkL2, ∃! c : StarkLadderDomain E₀ Δ, starkLadderShift E₀ Δ ζ c = y) ∧
    ∀ c : StarkLadderDomain E₀ Δ, ‖c.val‖ ≤ C * ‖starkLadderShift E₀ Δ ζ c‖

private theorem stark_integer_ladder_gap (E₀ Δ : ℝ) (hΔ : Δ ≠ 0) (ζ : ℂ)
    (hζ : ∀ n : ℤ, (starkEnergy E₀ Δ n : ℂ) ≠ ζ) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℤ, d ≤ ‖(starkEnergy E₀ Δ n : ℂ) - ζ‖ := by
  let q := (ζ - (E₀ : ℂ)) / (Δ : ℂ)
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  have he (n : ℤ) : (starkEnergy E₀ Δ n : ℂ) - ζ = (Δ : ℂ) * ((n : ℂ) - q) := by
    unfold starkEnergy
    dsimp [q]
    push_cast
    field_simp [hΔC] <;> ring
  have hq (n : ℤ) : (n : ℂ) ≠ q := by
    intro h
    apply hζ n
    apply sub_eq_zero.mp
    rw [he, h, sub_self, mul_zero]
  suffices H : ∃ d : ℝ, 0 < d ∧ ∀ n : ℤ, d ≤ ‖(n : ℂ) - q‖ by
    obtain ⟨d, hd, hb⟩ := H
    refine ⟨‖(Δ : ℂ)‖ * d, mul_pos (norm_pos_iff.mpr hΔC) hd, fun n => ?_⟩
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)
  by_cases hi : q.im = 0
  · let m : ℤ := ⌊q.re⌋
    have h₁ : (m : ℝ) < q.re := by
      apply lt_of_le_of_ne (Int.floor_le _)
      intro h
      apply hq m
      apply Complex.ext
      · simpa using h
      · simpa using hi.symm
    have h₂ : q.re < (m : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨min (q.re - m) ((m : ℝ) + 1 - q.re),
      lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂), fun n => ?_⟩
    apply le_trans _ (Complex.abs_re_le_norm ((n : ℂ) - q))
    have hRe : ((n : ℂ) - q).re = (n : ℝ) - q.re := by simp
    rw [hRe]
    by_cases hn : n ≤ m
    · have hb : (n : ℝ) ≤ m := by exact_mod_cast hn
      rw [abs_of_nonpos (by linarith : (n : ℝ) - q.re ≤ 0)]
      exact (min_le_left _ _).trans (by linarith)
    · have hb : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
      rw [abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) - q.re)]
      exact (min_le_right _ _).trans (by linarith)
  · refine ⟨|q.im|, abs_pos.mpr hi, fun n => ?_⟩
    simpa using Complex.abs_im_le_norm ((n : ℂ) - q)

private theorem stark_ladder_shift_apply (E₀ Δ : ℝ) (ζ : ℂ)
    (c : StarkLadderDomain E₀ Δ) (n : ℤ) :
    starkLadderShift E₀ Δ ζ c n = ((starkEnergy E₀ Δ n : ℂ) - ζ) * c.val n := by
  change (starkEnergy E₀ Δ n : ℂ) * c.val n - ζ * c.val n = _
  ring

/-- The graph is closed for any spectral shift. -/
theorem stark_ladder_graph_closed (E₀ Δ : ℝ) (ζ : ℂ) :
    IsClosed {p : StarkL2 × StarkL2 | ∃ c : StarkLadderDomain E₀ Δ,
      c.val = p.1 ∧ starkLadderShift E₀ Δ ζ c = p.2} := by
  let s := fun n : ℤ => {p : StarkL2 × StarkL2 |
    ((starkEnergy E₀ Δ n : ℂ) - ζ) * p.1 n = p.2 n}
  have hs : {p : StarkL2 × StarkL2 | ∃ c : StarkLadderDomain E₀ Δ,
      c.val = p.1 ∧ starkLadderShift E₀ Δ ζ c = p.2} = ⋂ n, s n := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iInter, s]
    constructor
    · rintro ⟨c, hc, hcp⟩ n
      rw [← hc, ← hcp, stark_ladder_shift_apply]
    · intro he
      have hD : Memℓp (fun n : ℤ => (starkEnergy E₀ Δ n : ℂ) * p.1 n) 2 := by
        have hfun : (fun n : ℤ => (starkEnergy E₀ Δ n : ℂ) * p.1 n) =
            fun n : ℤ => (p.2 + ζ • p.1) n := by
          funext n
          change _ = p.2 n + ζ * p.1 n
          rw [← he n]
          ring
        rw [hfun]
        exact lp.memℓp _
      let c : StarkLadderDomain E₀ Δ := ⟨p.1, hD⟩
      refine ⟨c, rfl, ?_⟩
      apply Subtype.ext
      funext n
      change starkLadderShift E₀ Δ ζ c n = p.2 n
      rw [stark_ladder_shift_apply]
      exact he n
  rw [hs]
  apply isClosed_iInter
  intro n
  let ev := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n
  exact isClosed_eq (continuous_const.mul (ev.continuous.comp continuous_fst))
    (ev.continuous.comp continuous_snd)

/-- The shifted diagonal operator has an everywhere-defined bounded inverse
exactly when the energy is outside the Wannier–Stark ladder. -/
theorem stark_ladder_resolvent_iff (E₀ Δ : ℝ) (hΔ : Δ ≠ 0) (ζ : ℂ) :
    StarkLadderResolvent E₀ Δ ζ ↔ ∀ n : ℤ, (starkEnergy E₀ Δ n : ℂ) ≠ ζ := by
  constructor
  · rintro ⟨C, _, hs, _⟩ n hn
    obtain ⟨c, hc, _⟩ := hs (lp.single 2 n (1 : ℂ))
    have he := congrArg (fun x : StarkL2 => x n) hc
    simp only [stark_ladder_shift_apply, hn, sub_self, zero_mul, lp.single_apply_self] at he
    exact zero_ne_one he
  · intro hζ
    obtain ⟨d, hd, hgap⟩ := stark_integer_ladder_gap E₀ Δ hΔ ζ hζ
    let a := fun n : ℤ => (starkEnergy E₀ Δ n : ℂ) - ζ
    have hne (n : ℤ) : a n ≠ 0 := sub_ne_zero.mpr (hζ n)
    have hinv (n : ℤ) : ‖(a n)⁻¹‖ ≤ d⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hd (hgap n)
    refine ⟨d⁻¹, inv_pos.mpr hd, ?_, ?_⟩
    · intro y
      have hy : Memℓp (fun n : ℤ => (a n)⁻¹ * y n) 2 := by
        apply memℓp_gen
        have hsum := (lp.memℓp y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num] at hsum ⊢
        simp only [Real.rpow_natCast] at hsum ⊢
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hsum.mul_left (d⁻¹ ^ 2))
        intro n
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hinv n) 2) (sq_nonneg _)
      let c : StarkL2 := ⟨_, hy⟩
      have hc (n : ℤ) : a n * c n = y n := by
        change a n * ((a n)⁻¹ * y n) = y n
        rw [← mul_assoc, mul_inv_cancel₀ (hne n), one_mul]
      have hD : Memℓp (fun n : ℤ => (starkEnergy E₀ Δ n : ℂ) * c n) 2 := by
        have hfun : (fun n : ℤ => (starkEnergy E₀ Δ n : ℂ) * c n) =
            fun n : ℤ => (y + ζ • c) n := by
          funext n
          change _ = y n + ζ * c n
          rw [← hc n]
          dsimp [a]
          ring
        rw [hfun]
        exact lp.memℓp _
      let v : StarkLadderDomain E₀ Δ := ⟨c, hD⟩
      refine ⟨v, ?_, fun w hw => ?_⟩
      · apply Subtype.ext
        funext n
        change starkLadderShift E₀ Δ ζ v n = y n
        rw [stark_ladder_shift_apply]
        exact hc n
      · apply Subtype.ext
        apply Subtype.ext
        funext n
        change w.val n = c n
        have hw' := congrArg (fun x : StarkL2 => x n) hw
        rw [stark_ladder_shift_apply] at hw'
        apply mul_left_cancel₀ (hne n)
        exact hw'.trans (hc n).symm
    · intro c
      let y := starkLadderShift E₀ Δ ζ c
      have hn (n : ℤ) : c.val n = (a n)⁻¹ * y n := by
        change c.val n = (a n)⁻¹ * (starkLadderShift E₀ Δ ζ c n)
        rw [stark_ladder_shift_apply]
        change c.val n = (a n)⁻¹ * (a n * c.val n)
        rw [← mul_assoc, inv_mul_cancel₀ (hne n), one_mul]
      have hb : ‖c.val‖ ≤ ‖((d⁻¹ : ℝ) : ℂ) • y‖ := by
        apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        intro n
        change ‖c.val n‖ ≤ ‖((d⁻¹ : ℝ) : ℂ) * y n‖
        rw [hn, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
        exact mul_le_mul_of_nonneg_right (hinv n) (norm_nonneg _)
      simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), y]
        using hb

/-- The graph action on its natural domain agrees with the tight-binding
formula after transfer to the site Hilbert space. -/
theorem stark_ladder_shift_site (E₀ t Δ : ℝ) (hΔ : Δ ≠ 0) (ζ : ℂ)
    (c : StarkLadderDomain E₀ Δ) (m : ℤ) :
    let U := (starkHilbertBasis t Δ hΔ).repr
    U.symm (starkLadderShift E₀ Δ ζ c) m =
      starkHamiltonian E₀ t Δ (U.symm c.val) m - ζ * U.symm c.val m := by
  let b := starkHilbertBasis t Δ hΔ
  let ev := fun n : ℤ => lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n
  let H : StarkL2 →L[ℂ] ℂ :=
    ((E₀ : ℂ) + (Δ : ℂ) * (m : ℂ) - ζ) • ev m -
      (t : ℂ) • (ev (m + 1) + ev (m - 1))
  have hH (ψ : StarkL2) : H ψ = starkHamiltonian E₀ t Δ ψ m - ζ * ψ m := by
    change ((E₀ : ℂ) + (Δ : ℂ) * (m : ℂ) - ζ) * ψ m -
      (t : ℂ) * (ψ (m + 1) + ψ (m - 1)) = _
    unfold starkHamiltonian
    ring
  have hLeft := (b.hasSum_repr_symm c.val).mapL H
  have hRight := (b.hasSum_repr_symm (starkLadderShift E₀ Δ ζ c)).mapL (ev m)
  have hterms (n : ℤ) : H (c.val n • b n) =
      ev m (starkLadderShift E₀ Δ ζ c n • b n) := by
    have hb : b n = starkL2State t Δ n := stark_hilbert_basis_eq_bessel t Δ hΔ n
    rw [map_smul, map_smul, stark_ladder_shift_apply, hH, hb]
    change c.val n * (starkHamiltonian E₀ t Δ (starkState t Δ n) m -
      ζ * starkState t Δ n m) =
      (((starkEnergy E₀ Δ n : ℂ) - ζ) * c.val n) * starkState t Δ n m
    rw [starkHamiltonian_starkState E₀ t Δ hΔ]
    ring
  change ev m (b.repr.symm (starkLadderShift E₀ Δ ζ c)) =
    starkHamiltonian E₀ t Δ (b.repr.symm c.val) m - ζ * b.repr.symm c.val m
  rw [← hH]
  exact hRight.unique (hLeft.congr_fun (fun n => (hterms n).symm))

/-- The spectrum of the closed ladder realization consists precisely
of the energies `E₀ + n Δ`. -/
theorem stark_ladder_spectrum_iff (E₀ Δ : ℝ) (hΔ : Δ ≠ 0) (ζ : ℂ) :
    ¬ StarkLadderResolvent E₀ Δ ζ ↔ ∃ n : ℤ, (starkEnergy E₀ Δ n : ℂ) = ζ := by
  rw [stark_ladder_resolvent_iff E₀ Δ hΔ ζ]
  push_neg <;> rfl

end Coelestis.SolidElectronic
