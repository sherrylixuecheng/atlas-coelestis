import Coelestis.CondensedMatter.LiebMattisSpinSLevels
import Coelestis.CondensedMatter.LiebMattisSpinSFlip

/-!
# CD-22 · The Lieb–Mattis ground multiplet for arbitrary site spins

Theory: Lieb and Mattis (1962). For a connected bipartite antiferromagnetic Heisenberg model
with site spins `S_x ≥ 1/2`, the ground level of the full Hamiltonian is exactly one multiplet
of total spin `|S_A - S_B|`: it is `(2|S_A - S_B| + 1)`-fold degenerate, and every ground
vector, of any magnetization, has total spin `|S_A - S_B|`.

Setting and assumptions (explicit hypotheses), as in `LiebMattisSpinSOrdering`: `G` a finite
connected simple graph (`hG`), bipartite with respect to `A` (`hAB`), antiferromagnetic
exchange `0 < J x y` on edges (`hJ`), site dimensions `d x ≥ 2`. `N = Σ (d x - 1) = 2 Σ S_x`,
`n* = min(2 S_A, 2 S_B)`, `E_n = lmGround G A J n` the sector ground energies and
`C = lmCasimir d` the ladder Casimir, equal to `(Σ_x S_x)²` (`lm_casimir_eq_bond_sum`).

Proved:
* `lm_casimir_commute_minus`: `C` commutes with the total lowering operator;
* `lm_spin_s_multiplet_energy`: `E_n = E_{n*}` for `n* ≤ n ≤ N - n*`;
* `lm_spin_s_full_ground`: every eigenvalue of the full Hamiltonian is at least `E_{n*}`;
* `lm_spin_s_ground_spin`: every eigenvector of the full Hamiltonian with energy `E_{n*}` has
  `C v = M(M+1) v`, `M = Σ S_x - n*`;
* `lm_spin_s_ground_degeneracy`: the eigenspace of the full Hamiltonian at `E_{n*}` has
  dimension `N - 2n* + 1`;
* `lm_spin_s_ground_spin_value`: `Σ S_x - n* = |S_A - S_B|`, so `N - 2n* + 1 = 2|S_A - S_B| + 1`.

Proof sketch: the ground vector `ψ` of the sector `n*` has total spin `M`
(`lm_spin_s_ground_casimir`). Its lowerings `(S⁻)^j ψ`, `j ≤ 2M`, keep the energy and the
Casimir, and do not vanish because `S⁺S⁻ = C - (S^z)² + S^z` has eigenvalue
`M(M+1) - m(m-1) > 0` for `-M < m ≤ M`. So `E_n ≤ E_{n*}` in the sectors `n* ≤ n ≤ N - n*`, and
the reverse holds by `lm_spin_s_global_ground`. Each such sector ground level is simple
(`lm_marshall_spin_s`), so its eigenvectors are multiples of `(S⁻)^(n-n*) ψ`. A full ground
vector splits into sector components (`H` commutes with the diagonal `S^z`); components
outside these sectors vanish by `lm_spin_s_global_ground_two_sided`. Hence the ground
eigenspace is spanned by the `2M + 1` lowered vectors, which lie in distinct sectors and are
linearly independent.

Version: a finite connected exchange graph, bipartite with respect to `A`, with
antiferromagnetic bonds `J > 0` on every edge. The 1962 theorem also allows ferromagnetic
couplings inside a sublattice (with `J ≥ 0` between the sublattices); those intra-sublattice
ferromagnetic bonds are not covered here.

Not covered: intra-sublattice ferromagnetic bonds (above), and the link between the `d x = 2`
case of this model and the spin-one-half occupation-basis model of CD-68 (the two are separate
models; no equivalence is proved).

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix Finset QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

/-- Ring identity behind `[C, S⁻] = 0`. -/
private lemma casimir_minus_ring {R : Type*} [Ring R] (P M Z : R)
    (hPM : P * M - M * P - (Z + Z) = 0) (hZM : Z * M - M * Z + M = 0) :
    (M * P + Z * (Z + 1)) * M = M * (M * P + Z * (Z + 1)) := by
  have key : (M * P + Z * (Z + 1)) * M - M * (M * P + Z * (Z + 1)) =
      M * (P * M - M * P - (Z + Z)) + Z * (Z * M - M * Z + M) + (Z * M - M * Z + M) * Z := by
    noncomm_ring
  rw [hPM, hZM] at key
  simp only [zero_mul, mul_zero, add_zero] at key
  exact sub_eq_zero.mp key

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- Every configuration has at most `N = Σ (d x - 1)` lowerings. -/
private lemma cfg_sum_le (c : LMCfg d) : ∑ x, (c x : ℕ) ≤ ∑ x, (d x - 1) :=
  sum_le_sum fun x _ => by have := (c x).2; omega

/-- A vector is the sum of its sector components. -/
private lemma sum_secProj (v : LMCfg d → ℝ) :
    ∑ k ∈ range (∑ x, (d x - 1) + 1), secProj k v = v := by
  funext c
  rw [Finset.sum_apply]
  simp only [secProj]
  rw [Finset.sum_ite_eq, if_pos (mem_range.mpr (Nat.lt_succ_of_le (cfg_sum_le c)))]

private lemma secProj_supp (k : ℕ) (v : LMCfg d → ℝ) :
    ∀ c, secProj k v c ≠ 0 → ∑ x, (c x : ℕ) = k := fun c hc => by
  by_contra h; exact hc (if_neg h)

private lemma secProj_smul (k : ℕ) (a : ℝ) (v : LMCfg d → ℝ) :
    secProj k (a • v) = a • secProj k v := by
  funext c; simp only [secProj, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- `S⁺S⁻ = C - (S^z)² + S^z`. -/
private lemma plus_minus_eq :
    lmTotPlus d * lmTotMinus d = lmCasimir d - lmTotZ d * lmTotZ d + lmTotZ d := by
  have h := lm_tot_plus_minus (d := d)
  rw [sub_eq_iff_eq_add] at h
  unfold lmCasimir
  rw [h, two_smul]
  noncomm_ring

/-- Lowering a sector vector of Casimir eigenvalue `λ` and `S^z = m` does not vanish
unless `λ = m(m-1)`. -/
private lemma minus_ne_zero {v : LMCfg d → ℝ} {k : ℕ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = k)
    (hvne : v ≠ 0) (lam : ℝ) (hC : lmCasimir d *ᵥ v = lam • v)
    (hlam : lam ≠ (lmSpinMax d - k) * (lmSpinMax d - k - 1)) : lmTotMinus d *ᵥ v ≠ 0 := by
  intro h0
  have hZ := lm_totZ_of_supp hv
  have h1 : (lmTotPlus d * lmTotMinus d) *ᵥ v =
      (lam - (lmSpinMax d - k) * (lmSpinMax d - k - 1)) • v := by
    rw [plus_minus_eq, add_mulVec, sub_mulVec, ← mulVec_mulVec, hZ, mulVec_smul, hZ, hC]
    ext c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← mulVec_mulVec, h0, mulVec_zero] at h1
  rcases smul_eq_zero.mp h1.symm with h | h
  · exact hlam (sub_eq_zero.mp h)
  · exact hvne h

/-- **The ladder Casimir commutes with the total lowering operator.** -/
theorem lm_casimir_commute_minus :
    lmCasimir d * lmTotMinus d = lmTotMinus d * lmCasimir d := by
  unfold lmCasimir
  apply casimir_minus_ring
  · rw [lm_tot_plus_minus, two_smul, sub_self]
  · rw [lm_tot_z_minus, neg_add_cancel]

/-- The lowered vectors `(S⁻)^j ψ`, `j ≤ 2M`, of a sector-`n₀` eigenvector `ψ` of total spin
`M = Σ S_x - n₀`. -/
private lemma lower_chain {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) {n₀ : ℕ}
    {ψ : LMCfg d → ℝ} (hψs : ∀ c, ψ c ≠ 0 → ∑ x, (c x : ℕ) = n₀) (hψne : ψ ≠ 0) {e : ℝ}
    (hE : H *ᵥ ψ = e • ψ)
    (hC : lmCasimir d *ᵥ ψ = ((lmSpinMax d - n₀) * (lmSpinMax d - n₀ + 1)) • ψ)
    (L : ℕ) (hL : (L : ℝ) = 2 * (lmSpinMax d - n₀)) :
    ∀ j ≤ L, (∀ c, (lmTotMinus d ^ j *ᵥ ψ) c ≠ 0 → ∑ x, (c x : ℕ) = n₀ + j) ∧
      lmTotMinus d ^ j *ᵥ ψ ≠ 0 ∧
      H *ᵥ (lmTotMinus d ^ j *ᵥ ψ) = e • (lmTotMinus d ^ j *ᵥ ψ) ∧
      lmCasimir d *ᵥ (lmTotMinus d ^ j *ᵥ ψ) =
        ((lmSpinMax d - n₀) * (lmSpinMax d - n₀ + 1)) • (lmTotMinus d ^ j *ᵥ ψ) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [pow_zero, one_mulVec, add_zero]
    exact ⟨hψs, hψne, hE, hC⟩
  | succ j ih =>
    intro hj
    obtain ⟨hs, hne, hEj, hCj⟩ := ih (by omega)
    rw [pow_succ', ← mulVec_mulVec]
    set φ := lmTotMinus d ^ j *ᵥ ψ
    refine ⟨fun c hc => by rw [lm_minus_supp hs c hc]; ring, ?_, ?_, ?_⟩
    · refine minus_ne_zero hs hne _ hCj fun heq => ?_
      set M := lmSpinMax d - n₀
      have hs' : lmSpinMax d = M + n₀ := by simp only [M]; ring
      have hjL : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
      rw [hs'] at heq
      push_cast at heq
      have hpos : 0 < ((j : ℝ) + 1) * (2 * M - j) := by
        apply mul_pos (by positivity)
        linarith
      have hzero : ((j : ℝ) + 1) * (2 * M - j) = 0 := by linear_combination heq
      linarith
    · rw [mulVec_mulVec, (lm_gen_commute_minus hHS hHP), ← mulVec_mulVec, hEj, mulVec_smul]
    · rw [mulVec_mulVec, lm_casimir_commute_minus, ← mulVec_mulVec, hCj, mulVec_smul]

/-- Ground data of the sector `n*` and its lowered multiplet. -/
private lemma multiplet_data (A : Finset V) {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (hHZ : H * lmTotZ d = lmTotZ d * H) (hHM : LMMarshall A H) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    2 * ns ≤ ∑ x, (d x - 1) ∧
    ∃ ψ : LMCfg d → ℝ, ∀ j ≤ ∑ x, (d x - 1) - 2 * ns,
      (∀ c, (lmTotMinus d ^ j *ᵥ ψ) c ≠ 0 → ∑ x, (c x : ℕ) = ns + j) ∧
      lmTotMinus d ^ j *ᵥ ψ ≠ 0 ∧
      H *ᵥ (lmTotMinus d ^ j *ᵥ ψ) =
        lmGroundOf H ns • (lmTotMinus d ^ j *ᵥ ψ) ∧
      lmCasimir d *ᵥ (lmTotMinus d ^ j *ᵥ ψ) =
        ((lmSpinMax d - ns) * (lmSpinMax d - ns + 1)) • (lmTotMinus d ^ j *ᵥ ψ) := by
  intro ns
  have hd1 : ∀ x, 1 ≤ d x := fun x => by have := hd x; omega
  have hsplit : ∑ x, (d x - 1) = ∑ x ∈ A, (d x - 1) + ∑ x ∈ Aᶜ, (d x - 1) :=
    (Finset.sum_add_sum_compl A _).symm
  have h2ns : 2 * ns ≤ ∑ x, (d x - 1) := by
    have h1 : ns ≤ ∑ x ∈ A, (d x - 1) := min_le_left _ _
    have h2 : ns ≤ ∑ x ∈ Aᶜ, (d x - 1) := min_le_right _ _
    omega
  refine ⟨h2ns, ?_⟩
  obtain ⟨⟨u, hu1, hu, -⟩, -⟩ := hHM ns (by omega)
  have hune : u ≠ 0 := by intro h; rw [h] at hu1; simp at hu1
  have hE : H *ᵥ lmExt u = lmGroundOf H ns • lmExt u :=
    lm_gen_ext_eigen hHZ hu
  have hC := lm_gen_ground_casimir A hHS hHP hHZ hHM hd ns (min_le_left _ _) (min_le_right _ _)
    (ext_supp u) hE
  refine ⟨lmExt u, lower_chain hHS hHP (ext_supp u) (ext_ne_zero hune) hE hC _ ?_⟩
  rw [Nat.cast_sub h2ns, ← lm_two_spinMax hd1]
  push_cast
  ring

/-- Form of `lm_spin_s_multiplet_energy` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_multiplet_energy (A : Finset V) {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (hHZ : H * lmTotZ d = lmTotZ d * H) (hHM : LMMarshall A H) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ n : ℕ, ns ≤ n → n ≤ ∑ x, (d x - 1) - ns →
      lmGroundOf H n = lmGroundOf H ns := by
  intro ns n hn1 hn2
  obtain ⟨h2ns, ψ, hchain⟩ := multiplet_data A hHS hHP hHZ hHM hd
  obtain ⟨hs, hne, hE, -⟩ := hchain (n - ns) (by omega)
  rw [show ns + (n - ns) = n by omega] at hs
  apply le_antisymm (lm_gen_ground_le hHS hs hne hE)
  obtain ⟨⟨u, hu1, hu, -⟩, -⟩ := hHM n (by omega)
  have hune : u ≠ 0 := by intro h; rw [h] at hu1; simp at hu1
  exact (lm_gen_global_ground A hHS hHP hHZ hHM hd).1 n (by omega) u _ hune hu

/-- **Ground energies of the ground multiplet sectors.** Under the Lieb–Mattis hypotheses, every
sector with `n* ≤ n ≤ N - n*` (that is `|S^z| ≤ |S_A - S_B|`) has the ground energy of the
sector `n*`. -/
theorem lm_spin_s_multiplet_energy (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ n : ℕ, ns ≤ n → n ≤ ∑ x, (d x - 1) - ns →
      lmGround (d := d) G A J n = lmGround (d := d) G A J ns := by
  exact lm_gen_multiplet_energy A (lm_heisenberg_isSymm G A J) (lm_heisenberg_commute_plus G A J)
    (lm_heisenberg_commute_z G A J) (lm_heisenberg_marshall G hG A hAB J hJ hd) hd

/-- Every sector-`n` vector of energy `E_{n*}`, `n* ≤ n ≤ N - n*`, is a multiple of the
lowered ground vector. -/
private lemma sector_spin (A : Finset V) {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (hHZ : H * lmTotZ d = lmTotZ d * H) (hHM : LMMarshall A H) (hd : ∀ x, 2 ≤ d x) {ψ : LMCfg d → ℝ}
    (hchain : ∀ j ≤ ∑ x, (d x - 1) - 2 * min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1)),
      (∀ c, (lmTotMinus d ^ j *ᵥ ψ) c ≠ 0 →
        ∑ x, (c x : ℕ) = min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1)) + j) ∧
      lmTotMinus d ^ j *ᵥ ψ ≠ 0 ∧
      H *ᵥ (lmTotMinus d ^ j *ᵥ ψ) =
        lmGroundOf H (min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))) •
          (lmTotMinus d ^ j *ᵥ ψ) ∧
      lmCasimir d *ᵥ (lmTotMinus d ^ j *ᵥ ψ) =
        ((lmSpinMax d - min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))) *
          (lmSpinMax d - min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1)) + 1)) •
            (lmTotMinus d ^ j *ᵥ ψ))
    {n : ℕ} (hn1 : min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1)) ≤ n)
    (hn2 : n ≤ ∑ x, (d x - 1) - min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1)))
    {v : LMCfg d → ℝ} (hv : ∀ c, v c ≠ 0 → ∑ x, (c x : ℕ) = n)
    (hEv : H *ᵥ v =
      lmGroundOf H (min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))) • v) :
    ∃ k : ℝ, v = k • (lmTotMinus d ^ (n - min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))) *ᵥ ψ) := by
  set ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
  obtain ⟨hs, hne, hE, -⟩ := hchain (n - ns) (by omega)
  rw [show ns + (n - ns) = n by omega] at hs
  set φ := lmTotMinus d ^ (n - ns) *ᵥ ψ
  have hEn := lm_gen_multiplet_energy A hHS hHP hHZ hHM hd n hn1 hn2
  obtain ⟨-, hrank⟩ := hHM n (by omega)
  have hφr : (fun c : LMSector d n => φ c.1) ≠ 0 := by
    intro h
    apply hne
    rw [← ext_res hs, h]
    funext c
    simp [lmExt]
  have hφE := lm_gen_res_eigen hs hE
  have hvE := lm_gen_res_eigen hv hEv
  rw [← hEn] at hφE hvE
  obtain ⟨k, hk⟩ := real_simple hrank hφr hφE hvE
  refine ⟨k, ?_⟩
  rw [← ext_res hv, ← ext_res hs, hk]
  funext c
  simp only [lmExt, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Form of `lm_spin_s_ground_spin` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_ground_spin (A : Finset V) {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (hHZ : H * lmTotZ d = lmTotZ d * H) (hHM : LMMarshall A H) (hHF : ∀ c c', H (lmFlip d c) (lmFlip d c') = H c c') (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ v : LMCfg d → ℝ, H *ᵥ v = lmGroundOf H ns • v →
      lmCasimir d *ᵥ v = ((lmSpinMax d - ns) * (lmSpinMax d - ns + 1)) • v := by
  intro ns v hEv
  obtain ⟨h2ns, ψ, hchain⟩ := multiplet_data A hHS hHP hHZ hHM hd
  have hcomp : ∀ k, lmCasimir d *ᵥ secProj k v =
      ((lmSpinMax d - ns) * (lmSpinMax d - ns + 1)) • secProj k v := by
    intro k
    have hEk : H *ᵥ secProj k v =
        lmGroundOf H ns • secProj k v := by
      rw [mulVec_secProj (hHZ), hEv, secProj_smul]
    by_cases hz : secProj k v = 0
    · rw [hz, mulVec_zero, smul_zero]
    obtain ⟨c0, hc0⟩ : ∃ c, secProj k v c ≠ 0 := by
      by_contra h; push_neg at h; exact hz (funext h)
    have hk0 := secProj_supp k v c0 hc0
    have hkN : k ≤ ∑ x, (d x - 1) := hk0 ▸ cfg_sum_le c0
    by_cases hrange : ns ≤ k ∧ k ≤ ∑ x, (d x - 1) - ns
    · obtain ⟨a, ha⟩ := sector_spin A hHS hHP hHZ hHM hd hchain hrange.1 hrange.2
        (secProj_supp k v) hEk
      obtain ⟨-, -, -, hC⟩ := hchain (k - ns) (by omega)
      rw [ha, mulVec_smul, hC, smul_comm]
    · exfalso
      have hres := lm_gen_res_eigen (secProj_supp k v) hEk
      have hrne : (fun c : LMSector d k => secProj k v c.1) ≠ 0 := by
        intro h
        exact hc0 (congrFun h ⟨c0, hk0⟩)
      have := lm_gen_two_sided A hHS hHP hHZ hHM hHF hd k hkN (by omega) _ _ hrne hres
      exact lt_irrefl _ this
  rw [← sum_secProj v, mulVec_sum, smul_sum]
  exact sum_congr rfl fun k _ => hcomp k

/-- **Every ground vector has total spin `|S_A - S_B|`.** Under the Lieb–Mattis hypotheses,
every eigenvector of the full Hamiltonian with the energy `E_{n*}`, with no restriction on its
magnetization, has Casimir eigenvalue `M(M+1)` with `M = Σ S_x - n* = |S_A - S_B|`. -/
theorem lm_spin_s_ground_spin (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ v : LMCfg d → ℝ, lmHeisenberg (d := d) G A J *ᵥ v = lmGround (d := d) G A J ns • v →
      lmCasimir d *ᵥ v = ((lmSpinMax d - ns) * (lmSpinMax d - ns + 1)) • v := by
  exact lm_gen_ground_spin A (lm_heisenberg_isSymm G A J) (lm_heisenberg_commute_plus G A J)
    (lm_heisenberg_commute_z G A J) (lm_heisenberg_marshall G hG A hAB J hJ hd)
    (lm_heisenberg_flip G A J) hd

/-- Form of `lm_spin_s_full_ground` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_full_ground (A : Finset V) {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (hHZ : H * lmTotZ d = lmTotZ d * H) (hHM : LMMarshall A H) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ (v : LMCfg d → ℝ) (a : ℝ), v ≠ 0 → H *ᵥ v = a • v →
      lmGroundOf H ns ≤ a := by
  intro ns v a hv hE
  obtain ⟨c0, hc0⟩ : ∃ c, v c ≠ 0 := by
    by_contra h; push_neg at h; exact hv (funext h)
  set k := ∑ x, (c0 x : ℕ)
  have hEk : H *ᵥ secProj k v = a • secProj k v := by
    rw [mulVec_secProj (hHZ), hE, secProj_smul]
  have hres := lm_gen_res_eigen (secProj_supp k v) hEk
  have hrne : (fun c : LMSector d k => secProj k v c.1) ≠ 0 := by
    intro h
    have := congrFun h ⟨c0, rfl⟩
    change secProj k v c0 = 0 at this
    rw [secProj, if_pos rfl] at this
    exact hc0 this
  exact (lm_gen_global_ground A hHS hHP hHZ hHM hd).1 k (cfg_sum_le c0) _ a hrne hres

/-- **Lieb–Mattis ground level of the full Hamiltonian.** Every eigenvalue of the full
spin-S Hamiltonian is at least `E_{n*}`. -/
theorem lm_spin_s_full_ground (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    ∀ (v : LMCfg d → ℝ) (a : ℝ), v ≠ 0 → lmHeisenberg (d := d) G A J *ᵥ v = a • v →
      lmGround (d := d) G A J ns ≤ a := by
  exact lm_gen_full_ground A (lm_heisenberg_isSymm G A J) (lm_heisenberg_commute_plus G A J)
    (lm_heisenberg_commute_z G A J) (lm_heisenberg_marshall G hG A hAB J hJ hd) hd

/-- Form of `lm_spin_s_ground_degeneracy` for any Hamiltonian `H` with the listed properties. -/
theorem lm_gen_ground_degeneracy (A : Finset V) {H : Matrix (LMCfg d) (LMCfg d) ℝ} (hHS : H.IsSymm) (hHP : H * lmTotPlus d = lmTotPlus d * H) (hHZ : H * lmTotZ d = lmTotZ d * H) (hHM : LMMarshall A H) (hHF : ∀ c c', H (lmFlip d c) (lmFlip d c') = H c c') (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (H))
      (lmGroundOf H ns)) = ∑ x, (d x - 1) - 2 * ns + 1 := by
  intro ns
  obtain ⟨h2ns, ψ, hchain⟩ := multiplet_data A hHS hHP hHZ hHM hd
  set L := ∑ x, (d x - 1) - 2 * ns
  let φ : Fin (L + 1) → (LMCfg d → ℝ) := fun j => lmTotMinus d ^ (j : ℕ) *ᵥ ψ
  have hφ : ∀ j : Fin (L + 1), _ := fun j => hchain j (Nat.lt_succ_iff.mp j.2)
  -- linear independence: the vectors lie in different sectors
  have hli : LinearIndependent ℝ φ := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    obtain ⟨hsi, hnei, -, -⟩ := hφ i
    obtain ⟨c0, hc0⟩ : ∃ c, φ i c ≠ 0 := by
      by_contra h; push_neg at h; exact hnei (funext h)
    have hci := hsi c0 hc0
    have h0 := congrFun hsum c0
    rw [Finset.sum_apply, Finset.sum_eq_single i] at h0
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_right hc0
    · intro j _ hji
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hz : φ j c0 = 0
      · rw [hz, mul_zero]
      · exfalso
        have hcj := (hφ j).1 c0 hz
        exact hji (Fin.ext (by omega))
    · intro h; exact absurd hi h
  have hspan : Module.End.eigenspace (Matrix.toLin' (H))
      (lmGroundOf H ns) = Submodule.span ℝ (Set.range φ) := by
    apply le_antisymm
    · intro v hv
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
      rw [← sum_secProj v]
      refine Submodule.sum_mem _ fun k _ => ?_
      have hEk : H *ᵥ secProj k v =
          lmGroundOf H ns • secProj k v := by
        rw [mulVec_secProj (hHZ), hv, secProj_smul]
      by_cases hz : secProj k v = 0
      · rw [hz]; exact Submodule.zero_mem _
      obtain ⟨c0, hc0⟩ : ∃ c, secProj k v c ≠ 0 := by
        by_contra h; push_neg at h; exact hz (funext h)
      have hk0 := secProj_supp k v c0 hc0
      have hkN : k ≤ ∑ x, (d x - 1) := hk0 ▸ cfg_sum_le c0
      by_cases hrange : ns ≤ k ∧ k ≤ ∑ x, (d x - 1) - ns
      · obtain ⟨a, ha⟩ := sector_spin A hHS hHP hHZ hHM hd hchain hrange.1 hrange.2
          (secProj_supp k v) hEk
        rw [ha]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k - ns, by omega⟩, rfl⟩)
      · exfalso
        have hres := lm_gen_res_eigen (secProj_supp k v) hEk
        have hrne : (fun c : LMSector d k => secProj k v c.1) ≠ 0 := by
          intro h
          exact hc0 (congrFun h ⟨c0, hk0⟩)
        exact lt_irrefl _
          (lm_gen_two_sided A hHS hHP hHZ hHM hHF hd k hkN (by omega) _ _ hrne hres)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact (hφ j).2.2.1
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Degeneracy of the Lieb–Mattis ground level.** Under the Lieb–Mattis hypotheses the
eigenspace of the full Hamiltonian at the ground energy `E_{n*}` has dimension
`N - 2n* + 1 = 2|S_A - S_B| + 1`: it is exactly one spin-`|S_A - S_B|` multiplet. -/
theorem lm_spin_s_ground_degeneracy (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (J : V → V → ℝ)
    (hJ : ∀ x y, G.Adj x y → 0 < J x y) (hd : ∀ x, 2 ≤ d x) :
    let ns := min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1))
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (lmHeisenberg (d := d) G A J))
      (lmGround (d := d) G A J ns)) = ∑ x, (d x - 1) - 2 * ns + 1 := by
  exact lm_gen_ground_degeneracy A (lm_heisenberg_isSymm G A J) (lm_heisenberg_commute_plus G A J)
    (lm_heisenberg_commute_z G A J) (lm_heisenberg_marshall G hG A hAB J hJ hd)
    (lm_heisenberg_flip G A J) hd

/-- **The ground spin is `|S_A - S_B|`.** With `S_A = Σ_{x ∈ A} S_x` and `S_B = Σ_{x ∉ A} S_x`,
`Σ S_x - n* = |S_A - S_B|`. -/
theorem lm_spin_s_ground_spin_value (A : Finset V) (hd : ∀ x, 1 ≤ d x) :
    lmSpinMax d - ((min (∑ x ∈ A, (d x - 1)) (∑ x ∈ Aᶜ, (d x - 1)) : ℕ) : ℝ) =
      |∑ x ∈ A, (((d x : ℝ) - 1) / 2) - ∑ x ∈ Aᶜ, (((d x : ℝ) - 1) / 2)| := by
  have hc : ∀ s : Finset V, ((∑ x ∈ s, (d x - 1) : ℕ) : ℝ) = 2 * ∑ x ∈ s, (((d x : ℝ) - 1) / 2) := by
    intro s
    rw [Nat.cast_sum, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Nat.cast_sub (hd x)]
    push_cast
    ring
  rw [Nat.cast_min, hc, hc, lmSpinMax, ← Finset.sum_add_sum_compl A]
  set a := ∑ x ∈ A, (((d x : ℝ) - 1) / 2)
  set b := ∑ x ∈ Aᶜ, (((d x : ℝ) - 1) / 2)
  rcases le_total a b with h | h
  · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

end

end Coelestis.CondensedMatter
