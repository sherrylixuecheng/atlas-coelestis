import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# CD-01 · Heisenberg exchange model (proof)

Proofs of the statements in `CoelestisStatements/CondensedMatter/HeisenbergModel.lean`, under the
same names. Catalogue id CD-01.

**Proof sketch.** On two distinct sites, `S_i · S_j` acts as `Σ_{b,c} (Σ_a S^a_{s_i b} S^a_{s_j c})
ψ(s with s_i := b, s_j := c)`, and the Fierz identity `Σ_a S^a_{xb} S^a_{yc} =
(2 δ_{xc} δ_{yb} − δ_{xb} δ_{yc}) / 4` (checked on the 16 index values) collapses this to
`(2 ψ(s ∘ (i j)) − ψ(s)) / 4`: the Dirac identity. So `H = −(J/4) Σ_e (2 P_e − 1)`. The swap
`P_ij` conjugates `S_k^a` into `S_{(i j) k}^a`, so it commutes with `S_tot^a = Σ_k S_k^a`; hence
`H` commutes with every `S_tot^a`, with `S_tot²` and with `S_tot⁻`. Every swap fixes
`|↑…↑⟩`, which gives its eigenvalue `−J|E|/4`, and the lowered states inherit it by commutation.
For the lower bound, `Re(ā (2b − a)) ≤ |b|²` termwise and `s ↦ s ∘ (i j)` permutes the
configurations, so `Re ⟨ψ, (2P_e − 1) ψ⟩ ≤ ‖ψ‖²` for each edge; multiply by `−J/4 ≤ 0`.
-/

namespace Coelestis.CondensedMatter

open Function Finset

/-- Basis configurations of `N` spin-½ sites: `s i = 0` is spin up, `s i = 1` spin down. -/
abbrev Config (N : ℕ) := Fin N → Fin 2

/-- Spin-½ matrices `Sᵃ = σᵃ / 2` for `a = x, y, z` (indices `0, 1, 2`), `ħ = 1`. -/
noncomputable def spinHalf : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1 / 2; 1 / 2, 0], !![0, -Complex.I / 2; Complex.I / 2, 0], !![1 / 2, 0; 0, -1 / 2]]

/-- The single-site operator `A` acting on site `i` of the `2^N`-dimensional space:
`(A_i ψ)(s) = Σ_b A_{s_i b} ψ(s with s_i := b)`. -/
noncomputable def siteOp {N : ℕ} (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.End ℂ (Config N → ℂ) where
  toFun ψ s := ∑ b, A (s i) b * ψ (update s i b)
  map_add' ψ φ := by funext s; simp [mul_add, sum_add_distrib]
  map_smul' c ψ := by funext s; simp [Fin.sum_univ_two]; ring

/-- Spin component `S_i^a` at site `i`. -/
noncomputable def spinOp {N : ℕ} (i : Fin N) (a : Fin 3) : Module.End ℂ (Config N → ℂ) :=
  siteOp i (spinHalf a)

/-- Total spin component `S_tot^a = Σ_i S_i^a`. -/
noncomputable def totalSpin {N : ℕ} (a : Fin 3) : Module.End ℂ (Config N → ℂ) :=
  ∑ i, spinOp i a

/-- Total spin squared `S_tot² = Σ_a (S_tot^a)²`. -/
noncomputable def totalSpinSq {N : ℕ} : Module.End ℂ (Config N → ℂ) :=
  ∑ a, totalSpin a * totalSpin a

/-- Total lowering operator `S_tot⁻ = S_tot^x − i S_tot^y`. -/
noncomputable def totalLowering {N : ℕ} : Module.End ℂ (Config N → ℂ) :=
  totalSpin 0 - Complex.I • totalSpin 1

/-- The exchange coupling `S_i · S_j = Σ_a S_i^a S_j^a`. -/
noncomputable def heisenbergSpinDot {N : ℕ} (i j : Fin N) : Module.End ℂ (Config N → ℂ) :=
  ∑ a, spinOp i a * spinOp j a

/-- The site-exchange operator `(P_ij ψ)(s) = ψ(s ∘ (i j))`. -/
noncomputable def swapOp {N : ℕ} (i j : Fin N) : Module.End ℂ (Config N → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun s : Config N => s ∘ Equiv.swap i j

/-- The Heisenberg Hamiltonian `H = −J Σ_{(i,j) ∈ E} S_i · S_j` on the edge set `E`. -/
noncomputable def heisenberg {N : ℕ} (J : ℝ) (E : Finset (Fin N × Fin N)) :
    Module.End ℂ (Config N → ℂ) :=
  -(J : ℂ) • ∑ e ∈ E, heisenbergSpinDot e.1 e.2

/-- The fully polarized state `|↑↑…↑⟩`. -/
noncomputable def polarized {N : ℕ} : Config N → ℂ := Pi.single (fun _ => 0) 1

/-! ### Dirac identity -/

private theorem fierz (x y : Fin 2) (g : Fin 2 → Fin 2 → ℂ) :
    ∑ a, ∑ b, spinHalf a x b * ∑ c, spinHalf a y c * g b c =
      (1 / 4 : ℂ) * (2 * g y x - g x y) := by
  fin_cases x <;> fin_cases y <;>
    simp [Fin.sum_univ_succ, spinHalf] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem update_swap {N : ℕ} {i j : Fin N} (hij : i ≠ j) (s : Config N) :
    update (update s i (s j)) j (s i) = s ∘ Equiv.swap i j := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp [Equiv.swap_apply_right]
  by_cases hki : k = i
  · subst hki; simp [hkj, Equiv.swap_apply_left]
  · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

private theorem siteOp_apply {N : ℕ} (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Config N → ℂ)
    (s : Config N) : siteOp i A ψ s = ∑ b, A (s i) b * ψ (update s i b) := rfl

/-- **Dirac exchange identity.** For distinct sites, `S_i · S_j = (2 P_ij − 1) / 4`. -/
theorem spinDot_eq_swap {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    heisenbergSpinDot i j = (1 / 4 : ℂ) • ((2 : ℂ) • swapOp i j - 1) := by
  apply LinearMap.ext; intro ψ; funext s
  have key := fierz (s i) (s j) fun b c => ψ (update (update s i b) j c)
  simp only [update_eq_self, update_swap hij] at key
  simp only [heisenbergSpinDot, spinOp, LinearMap.sum_apply, Finset.sum_apply, mul_apply_eq_comp,
    siteOp_apply, update_of_ne hij.symm, swapOp,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.funLeft_apply, one_apply_eq_self,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [key]

/-! ### Total-spin conservation -/

private theorem swapOp_mul_siteOp {N : ℕ} (i j k : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    swapOp i j * siteOp k A = siteOp (Equiv.swap i j k) A * swapOp i j := by
  apply LinearMap.ext; intro ψ; funext s
  simp only [mul_apply_eq_comp, swapOp, LinearMap.funLeft_apply, siteOp_apply]
  refine sum_congr rfl fun b _ => ?_
  congr 2
  rw [update_comp_equiv]; simp

private theorem swapOp_commute_totalSpin {N : ℕ} (i j : Fin N) (a : Fin 3) :
    Commute (swapOp i j) (totalSpin a) := by
  simp only [Commute, SemiconjBy, totalSpin, mul_sum, sum_mul, spinOp, swapOp_mul_siteOp]
  exact Equiv.sum_comp (Equiv.swap i j) (fun k => siteOp k (spinHalf a) * swapOp i j)

private theorem heisenberg_eq_swap {N : ℕ} (J : ℝ) {E : Finset (Fin N × Fin N)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    heisenberg J E = -(J : ℂ) • ∑ e ∈ E, (1 / 4 : ℂ) • ((2 : ℂ) • swapOp e.1 e.2 - 1) := by
  rw [heisenberg, sum_congr rfl fun e he => spinDot_eq_swap (hE e he)]

/-- **SU(2) invariance.** `[H, S_tot^a] = 0` for each component `a = x, y, z`. -/
theorem heisenberg_commute_totalSpin {N : ℕ} (J : ℝ) (E : Finset (Fin N × Fin N))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (a : Fin 3) :
    Commute (heisenberg J E) (totalSpin a) := by
  rw [heisenberg_eq_swap J hE]
  refine Commute.smul_left (Commute.sum_left _ _ _ fun e _ => ?_) _
  exact Commute.smul_left (((swapOp_commute_totalSpin _ _ a).smul_left _).sub_left
    (Commute.one_left _)) _

/-- **Total-spin conservation.** `[H, S_tot²] = 0`. -/
theorem heisenberg_commute_totalSpinSq {N : ℕ} (J : ℝ) (E : Finset (Fin N × Fin N))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    Commute (heisenberg J E) totalSpinSq :=
  Commute.sum_right _ _ _ fun a _ =>
    (heisenberg_commute_totalSpin J E hE a).mul_right (heisenberg_commute_totalSpin J E hE a)

/-! ### Ferromagnetic ground state -/

private theorem swapOp_polarized {N : ℕ} (i j : Fin N) : swapOp i j polarized = polarized := by
  funext s
  simp only [swapOp, LinearMap.funLeft_apply, polarized]
  have : (s ∘ Equiv.swap i j = fun _ => (0 : Fin 2)) ↔ s = fun _ => 0 := by
    constructor
    · intro h; funext k; simpa using congrFun h (Equiv.swap i j k)
    · intro h; subst h; rfl
  by_cases hs : s = fun _ => 0
  · rw [hs]; rfl
  · simp [hs, mt this.mp hs]

/-- **Polarized eigenstate.** `H |↑…↑⟩ = −(J |E| / 4) |↑…↑⟩`. -/
theorem heisenberg_polarized {N : ℕ} (J : ℝ) (E : Finset (Fin N × Fin N))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    heisenberg J E polarized = ((-(J * E.card / 4) : ℝ) : ℂ) • polarized := by
  rw [heisenberg_eq_swap J hE]
  funext s
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, swapOp_polarized,
    one_apply_eq_self, Pi.smul_apply, smul_eq_mul, sum_const, nsmul_eq_mul]
  simp; ring

private theorem sz_sum (x : Fin 2) (f : Fin 2 → ℂ) :
    ∑ b, spinHalf 2 x b * f b = spinHalf 2 x x * f x := by
  fin_cases x <;> simp [Fin.sum_univ_two, spinHalf]

/-- `S_tot^z |↑…↑⟩ = (N/2) |↑…↑⟩`: the polarized state has maximal `S_tot^z`. -/
theorem totalSpin_z_polarized {N : ℕ} :
    totalSpin 2 (polarized (N := N)) = ((N : ℂ) / 2) • polarized := by
  funext s
  simp only [totalSpin, spinOp, LinearMap.sum_apply, Finset.sum_apply, siteOp_apply, sz_sum,
    update_eq_self, Pi.smul_apply, smul_eq_mul]
  by_cases hs : s = fun _ => 0
  · subst hs
    simp [spinHalf, polarized]
    ring
  · simp [polarized, hs]

/-- **Ferromagnetic multiplet.** Every lowered state `(S_tot⁻)ᵏ |↑…↑⟩` satisfies the same
eigenvalue equation as `|↑…↑⟩`, with energy `−J |E| / 4`. -/
theorem heisenberg_lowering_pow_polarized {N : ℕ} (J : ℝ) (E : Finset (Fin N × Fin N))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (k : ℕ) :
    heisenberg J E ((totalLowering ^ k) polarized) =
      ((-(J * E.card / 4) : ℝ) : ℂ) • (totalLowering ^ k) polarized := by
  have hL : Commute (heisenberg J E) totalLowering :=
    (heisenberg_commute_totalSpin J E hE 0).sub_right
      ((heisenberg_commute_totalSpin J E hE 1).smul_right _)
  rw [← mul_apply_eq_comp, (hL.pow_right k).eq, mul_apply_eq_comp,
    heisenberg_polarized J E hE, map_smul]

private theorem re_term_le (a b : ℂ) :
    (star a * ((1 / 4 : ℂ) * (2 * b - a))).re ≤ ‖b‖ ^ 2 / 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]

private def swapConfig {N : ℕ} (i j : Fin N) : Config N ≃ Config N where
  toFun s := s ∘ Equiv.swap i j
  invFun s := s ∘ Equiv.swap i j
  left_inv s := by funext k; simp
  right_inv s := by funext k; simp

/-- **Ferromagnetic lower bound.** For `J ≥ 0`, `⟨ψ, H ψ⟩ ≥ −(J |E| / 4) ‖ψ‖²` for every state,
together with `heisenberg_polarized`, `−J |E| / 4` is the ground-state energy. -/
theorem heisenberg_expect_ge {N : ℕ} (J : ℝ) (E : Finset (Fin N × Fin N))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (hJ : 0 ≤ J) (ψ : Config N → ℂ) :
    -(J * E.card / 4) * ∑ s, ‖ψ s‖ ^ 2 ≤ (∑ s, star (ψ s) * heisenberg J E ψ s).re := by
  have hrewrite : (∑ s, star (ψ s) * heisenberg J E ψ s) =
      -(J : ℂ) * ∑ e ∈ E, ∑ s,
        star (ψ s) * ((1 / 4 : ℂ) * (2 * ψ (s ∘ Equiv.swap e.1 e.2) - ψ s)) := by
    rw [heisenberg_eq_swap J hE]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, swapOp,
      LinearMap.funLeft_apply, one_apply_eq_self, Pi.smul_apply, Finset.sum_apply,
      Pi.sub_apply, smul_eq_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun s _ => by ring
  have hedge : ∀ e ∈ E, (∑ s, star (ψ s) *
      ((1 / 4 : ℂ) * (2 * ψ (s ∘ Equiv.swap e.1 e.2) - ψ s))).re ≤ (∑ s, ‖ψ s‖ ^ 2) / 4 := by
    intro e _
    rw [Complex.re_sum]
    calc _ ≤ ∑ s, ‖ψ (s ∘ Equiv.swap e.1 e.2)‖ ^ 2 / 4 := sum_le_sum fun s _ => re_term_le _ _
      _ = (∑ s, ‖ψ s‖ ^ 2) / 4 := by
        rw [← sum_div]
        congr 1
        exact Equiv.sum_comp (swapConfig e.1 e.2) (fun s => ‖ψ s‖ ^ 2)
  rw [hrewrite, ← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.re_sum]
  have hsum := sum_le_sum hedge
  rw [sum_const, nsmul_eq_mul] at hsum
  nlinarith [hsum]

end Coelestis.CondensedMatter

-- ==== appended: R-POOL-5 (Claude Opus 5.5 medium, 2026-12-25) ====
/-! Appended at registration (2026-12-25 round) from the module `Coelestis.CondensedMatter.HeisenbergLoweringNorm`. -/
section

/-!
# CD-01 · Lowered ferromagnetic states of the Heisenberg model are nonzero

**Theory.** In the spin-½ Heisenberg ferromagnet the fully polarized state `|↑…↑⟩` and its
total-spin lowerings `(S_tot⁻)ᵏ |↑…↑⟩` form the ferromagnetic ground multiplet. CD-01.5 shows that
every lowered state satisfies the eigenvalue equation; this module shows they are genuine
eigenvectors for `k ≤ N` by computing them exactly:
`(S_tot⁻)ᵏ |↑…↑⟩ = k! Σ_{s with k down spins} |s⟩`, so
`‖(S_tot⁻)ᵏ |↑…↑⟩‖² = (k!)² C(N, k) = k! · N!/(N − k)!`, which is positive for `k ≤ N` and zero
for `k > N`.

**Setting and assumptions.** `N` spin-½ sites, state space `(Fin N → Fin 2) → ℂ` with basis
configurations (`0` = up, `1` = down), `ħ = 1`, `S_tot⁻ = S_tot^x − i S_tot^y` as in
`CondensedMatter.HeisenbergModel`; `N!/(N − k)!` is written `N.descFactorial k`. The norm is the
Euclidean norm `Σ_s |ψ(s)|²` in the configuration basis. For the eigenvector statement the edge
set has no self-loops (as in CD-01.5).

**Proof sketch.** `S_tot⁻` acts by `(S⁻ψ)(s) = Σ_{i : s_i = ↓} ψ(s with s_i := ↑)`. By induction,
`(S⁻)ᵏ|↑…↑⟩(s) = k!` if `s` has exactly `k` down spins and `0` otherwise: flipping a down spin
of a configuration with `d` down spins leaves `d − 1`, and there are `d` such sites, so the sum
is `d · [d − 1 = k] k! = [d = k + 1] (k + 1)!`. Configurations are in bijection with their sets
of down sites, so there are `C(N, k)` with `k` down spins, and `k! · C(N, k) = N!/(N − k)!`.

**Not covered.** `S_tot² = (N/2)(N/2 + 1)` on the multiplet, uniqueness of the ferromagnetic
ground multiplet on connected graphs, spin `> ½`, and the antiferromagnet.

Catalogue id CD-01 (proposed CD-01.8–CD-01.11). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.CondensedMatter

open Function Finset

/-- `S_tot⁻` flips one down spin back up: `(S⁻ψ)(s) = Σ_{i : s_i = ↓} ψ(s with s_i := ↑)`. -/
private theorem totalLowering_apply' {N : ℕ} (ψ : Config N → ℂ) (s : Config N) :
    totalLowering ψ s = ∑ i, if s i = 1 then ψ (update s i 0) else 0 := by
  simp only [totalLowering, totalSpin, spinOp, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (∑ b, spinHalf 0 (s i) b * ψ (update s i b)) -
      Complex.I * ∑ b, spinHalf 1 (s i) b * ψ (update s i b) = _
  generalize s i = x
  fin_cases x
  · simp [Fin.sum_univ_two, spinHalf]
    linear_combination (ψ (update s i 1) / 2) * Complex.I_sq
  · simp [Fin.sum_univ_two, spinHalf]
    linear_combination (-(ψ (update s i 0) / 2)) * Complex.I_sq

private theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 :=
  (Fin.exists_fin_two (p := fun j => x = j)).mp ⟨x, rfl⟩

theorem totalLowering_pow_polarized_apply {N : ℕ} (k : ℕ) (s : Config N) :
    (totalLowering ^ k) (polarized (N := N)) s =
      if (univ.filter fun i => s i = 1).card = k then (k.factorial : ℂ) else 0 := by
  induction k generalizing s with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, polarized, Nat.factorial_zero, Nat.cast_one]
    have hiff : (univ.filter fun i => s i = 1).card = 0 ↔ s = fun _ => 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      constructor
      · intro h; funext i
        exact (fin_two_cases (s i)).resolve_right (h (mem_univ i))
      · rintro rfl i _; simp
    by_cases hs : s = fun _ => 0
    · subst hs; simp
    · rw [Pi.single_apply, if_neg hs, if_neg (mt hiff.mp hs)]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, totalLowering_apply']
    simp only [ih]
    rw [← Finset.sum_filter]
    have hcongr : ∀ i ∈ univ.filter (fun i => s i = 1),
        (if (univ.filter fun j => update s i 0 j = 1).card = k then (k.factorial : ℂ) else 0) =
          if (univ.filter fun j => s j = 1).card - 1 = k then (k.factorial : ℂ) else 0 := by
      intro i hi
      have herase : (univ.filter fun j => update s i 0 j = 1) =
          (univ.filter fun j => s j = 1).erase i := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_apply, hji]
      rw [herase, card_erase_of_mem hi]
    rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul]
    by_cases h1 : (univ.filter fun i => s i = 1).card = k + 1
    · rw [if_pos (by omega), if_pos h1, h1, Nat.factorial_succ]
      push_cast; ring
    · rw [if_neg h1]
      by_cases h0 : (univ.filter fun i => s i = 1).card = 0
      · rw [h0]; simp
      · rw [if_neg (by omega)]; simp

theorem totalLowering_pow_polarized_normSq {N : ℕ} (k : ℕ) :
    ∑ s : Config N, ‖(totalLowering ^ k) (polarized (N := N)) s‖ ^ 2 =
      ((k.factorial * N.descFactorial k : ℕ) : ℝ) := by
  have hterm : ∀ s : Config N, ‖(totalLowering ^ k) (polarized (N := N)) s‖ ^ 2 =
      if (univ.filter fun i => s i = 1).card = k then ((k.factorial : ℝ) ^ 2) else 0 := by
    intro s
    rw [totalLowering_pow_polarized_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
  have hcard : (univ.filter fun s : Config N => (univ.filter fun i => s i = 1).card = k).card =
      N.choose k := by
    have hchoose : N.choose k = (powersetCard k (univ : Finset (Fin N))).card := by simp
    rw [hchoose]
    let e : Config N ≃ Finset (Fin N) :=
      { toFun := fun s => univ.filter fun i => s i = 1
        invFun := fun t i => if i ∈ t then 1 else 0
        left_inv := fun s => by
          funext i
          rcases fin_two_cases (s i) with h | h <;> simp [h]
        right_inv := fun t => by
          ext i
          by_cases hi : i ∈ t <;> simp [hi] }
    exact card_equiv e fun s => by simp [e]
  rw [hcard, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; ring

theorem totalLowering_pow_polarized_ne_zero {N k : ℕ} (hk : k ≤ N) :
    (totalLowering ^ k) (polarized (N := N)) ≠ 0 := by
  intro h0
  have hsum := totalLowering_pow_polarized_normSq (N := N) k
  rw [h0] at hsum
  have hzero : ((k.factorial * N.descFactorial k : ℕ) : ℝ) = 0 := by
    rw [← hsum]; simp
  have hpos : 0 < k.factorial * N.descFactorial k :=
    Nat.mul_pos k.factorial_pos
      (Nat.pos_of_ne_zero fun h => absurd (Nat.descFactorial_eq_zero_iff_lt.mp h) (not_lt.mpr hk))
  exact hpos.ne' (by exact_mod_cast hzero)

theorem heisenberg_lowering_pow_polarized_eigenvector {N : ℕ} (J : ℝ)
    (E : Finset (Fin N × Fin N)) (hE : ∀ e ∈ E, e.1 ≠ e.2) {k : ℕ} (hk : k ≤ N) :
    (totalLowering ^ k) (polarized (N := N)) ≠ 0 ∧
      heisenberg J E ((totalLowering ^ k) polarized) =
        ((-(J * E.card / 4) : ℝ) : ℂ) • (totalLowering ^ k) polarized :=
  ⟨totalLowering_pow_polarized_ne_zero hk, heisenberg_lowering_pow_polarized J E hE k⟩

end Coelestis.CondensedMatter

end
