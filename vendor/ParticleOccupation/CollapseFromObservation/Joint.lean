import CollapseFromObservation.Basic

set_option linter.style.header false

/-!
# Part 3, the mathematics of the overlap: the joint wave and what the photon's outcomes do

The hypothesis, step 2 (msg_846): "An observation is a photon whose wave overlaps the observed wave
in the internal dimensions, and whose own outcome differs according to which part of the observed
wave it met."

**The joint wave.** The observed wave on its fibre has parts `b λ` (its components in `k` classes);
the photon, after meeting part `λ`, is in the state `φ λ` on its own fibre. The joint wave is
`Ψ(i, r) = ∑_λ b_λ(i) φ_λ(r)`, and the joint pairing is the pairing on the product of the two
fibres (II-granularity, "The joint pattern of two identical patterns": "With the registered product
measure"; its equation (16) uses `⟨a⊗b, c⊗d⟩ = ⟨a,c⟩⟨b,d⟩`). Its form is the premise JOINT
(UNTRACED, of the kind of EX-P05's pair amplitude); this module proves what follows from it.

**What is proved here (mathematics on JOINT).**
* `jpair_joint`: the joint pairing of two such waves is `∑_{λ,μ} ⟨b_λ, b'_μ⟩⟨φ_λ, φ'_μ⟩`.
* `occ_joint`: the data that comparisons on the observed fibre alone read (the occupation matrix,
  as II-granularity uses it) is `∑_{λ,μ} b_λ b_μ† ⟨φ_μ, φ_λ⟩`: every cross term between two parts
  carries the pairing of the photon's two outcomes.
* `contract_parts`: for orthogonal parts the cross term between parts `λ` and `μ` is exactly
  `Q_λ Q_μ ⟨φ_μ, φ_λ⟩`; it vanishes exactly when the photon's two outcomes have zero pairing
  (`cross_term_eq_zero_iff`). This is the strength the documents give the observation: zero
  pairing (II-geometry: disjoint support gives zero pairing, `tagsOrthonormal_of_disjoint`).
* With zero pairing and unit tags: the observed fibre's data is the sum of the parts' own data
  (`occ_joint_orthonormal`); it is blind to every relative phase between parts (`occ_rephase`),
  while a nonzero pairing lets it see one (`occ_sees_relative_sign`); no single wave on the
  observed fibre has this data once two parts are occupied (`no_single_wave`); the canonical
  potentials add on the parts' separate variables, the form II-granularity gives for independently
  prepared separated packets (`jpair_joint_orthonormal`); the parts exhaust the action
  (`jaction_joint_orthonormal`).
* Without a distinguishing photon (one common tag) the data is that of the one wave `∑_λ b_λ`
  (`occ_common_tag`).
-/

open Finset

namespace CollapseFromObservation

variable {n m k : ℕ}

/-- **The joint wave** of the observed wave's parts `b` and the photon's outcomes `φ`:
`Ψ(i, r) = ∑_λ b_λ(i) φ_λ(r)`. Its form is the premise JOINT (UNTRACED). -/
def joint (b : Fin k → Fin n → ℂ) (φ : Fin k → Fin m → ℂ) : Fin n × Fin m → ℂ :=
  fun p => ∑ l, b l p.1 * φ l p.2

/-- The pairing on the product of the two fibres. -/
def jpair (Ψ Φ : Fin n × Fin m → ℂ) : ℂ := ∑ p, star (Ψ p) * Φ p

/-- The action of a joint wave. -/
def jaction (Ψ : Fin n × Fin m → ℂ) : ℝ := ∑ p, Complex.normSq (Ψ p)

/-- **The observed fibre's data**: the occupation matrix `M(i, j) = ∑_r Ψ(i, r) conj Ψ(j, r)`.
Every comparison made on the observed fibre alone reads the joint wave through `M`. -/
def occ (Ψ : Fin n × Fin m → ℂ) : Fin n → Fin n → ℂ :=
  fun i j => ∑ r, Ψ (i, r) * star (Ψ (j, r))

/-- A contraction of observed-fibre data with two waves, `∑_{i,j} conj u_i M(i,j) v_j`. -/
def contract (M : Fin n → Fin n → ℂ) (u v : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, star (u i) * M i j * v j

/-- The photon's outcomes are distinguishable with zero pairing, and each has unit norm. -/
def TagsOrthonormal (φ : Fin k → Fin m → ℂ) : Prop :=
  ∀ l l', pair (φ l) (φ l') = if l = l' then 1 else 0

/-- The parts of the observed wave are pairwise orthogonal (components in orthogonal classes). -/
def PartsOrthogonal (b : Fin k → Fin n → ℂ) : Prop :=
  ∀ l l', l ≠ l' → pair (b l) (b l') = 0

/-- Rephasing every part separately, `b_λ ↦ e^{iα_λ} b_λ`. -/
noncomputable def rephase (α : Fin k → ℝ) (b : Fin k → Fin n → ℂ) : Fin k → Fin n → ℂ :=
  fun l => Complex.exp ((α l : ℂ) * Complex.I) • b l

theorem jpair_joint (b b' : Fin k → Fin n → ℂ) (φ φ' : Fin k → Fin m → ℂ) :
    jpair (joint b φ) (joint b' φ') = ∑ l, ∑ l', pair (b l) (b' l') * pair (φ l) (φ' l') := by
  unfold jpair joint pair
  rw [Fintype.sum_prod_type]
  simp only [star_sum, star_mul', Finset.sum_mul_sum]
  refine (sum_swap4 _).trans ?_
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  ring

theorem occ_joint (b : Fin k → Fin n → ℂ) (φ : Fin k → Fin m → ℂ) (i j : Fin n) :
    occ (joint b φ) i j = ∑ l, ∑ l', b l i * star (b l' j) * pair (φ l') (φ l) := by
  unfold occ joint pair
  conv_lhs => simp only [star_sum, star_mul', Finset.sum_mul_sum]
  conv_rhs => simp only [Finset.mul_sum]
  refine (sum_swap3 _).trans ?_
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ =>
    Finset.sum_congr rfl fun r _ => ?_
  ring

/-- A contraction of data of the form `∑_{λ,μ} b_λ b_μ† w(μ, λ)` with two waves. -/
theorem contract_weighted (b : Fin k → Fin n → ℂ) (w : Fin k → Fin k → ℂ) (u v : Fin n → ℂ) :
    contract (fun i j => ∑ l, ∑ l', b l i * star (b l' j) * w l' l) u v =
      ∑ l, ∑ l', pair u (b l) * pair (b l') v * w l' l := by
  unfold contract pair
  conv_lhs => simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs =>
    enter [2, l, 2, l']
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
  refine (sum_swap4 _).trans ?_
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem contract_occ_joint (b : Fin k → Fin n → ℂ) (φ : Fin k → Fin m → ℂ) (u v : Fin n → ℂ) :
    contract (occ (joint b φ)) u v =
      ∑ l, ∑ l', pair u (b l) * pair (b l') v * pair (φ l') (φ l) := by
  have h := contract_weighted b (fun a c => pair (φ a) (φ c)) u v
  have hocc : occ (joint b φ) =
      fun i j => ∑ l, ∑ l', b l i * star (b l' j) * (fun a c => pair (φ a) (φ c)) l' l := by
    funext i j
    exact occ_joint b φ i j
  rw [hocc]
  exact h

theorem contract_smul_right (M : Fin n → Fin n → ℂ) (u v : Fin n → ℂ) (c : ℂ) :
    contract M u (c • v) = c * contract M u v := by
  unfold contract
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem action_smul_unit (x : ℝ) (v : Fin n → ℂ) :
    action (Complex.exp ((x : ℂ) * Complex.I) • v) = action v := by
  unfold action
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, normSq_exp_real_mul_I, one_mul]

theorem rephase_orthogonal {b : Fin k → Fin n → ℂ} (hb : PartsOrthogonal b) (α : Fin k → ℝ) :
    PartsOrthogonal (rephase α b) := by
  intro l l' h
  unfold rephase
  rw [pair_smul_left, pair_smul_right, hb l l' h, mul_zero, mul_zero]

/-- **The cross term between two orthogonal parts** in the observed fibre's data is
`Q_λ Q_μ ⟨φ_μ, φ_λ⟩`: the pairing of the photon's two outcomes times the two parts' actions. -/
theorem contract_parts {b : Fin k → Fin n → ℂ} (hb : PartsOrthogonal b) (φ : Fin k → Fin m → ℂ)
    (l l' : Fin k) :
    contract (occ (joint b φ)) (b l) (b l') =
      (action (b l) : ℂ) * (action (b l') : ℂ) * pair (φ l') (φ l) := by
  rw [contract_occ_joint, Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single l']
    · rw [pair_self, pair_self]
    · intro μ _ hμ
      rw [hb μ l' hμ]; ring
    · intro h; exact absurd (mem_univ l') h
  · intro μ _ hμ
    rw [hb l μ (Ne.symm hμ)]
    simp
  · intro h; exact absurd (mem_univ l) h

/-- **Separation at the strength of zero pairing.** For two occupied orthogonal parts, the cross
term between them in the observed fibre's data vanishes exactly when the photon's two outcomes
have zero pairing. Mathematics on JOINT. -/
theorem cross_term_eq_zero_iff {b : Fin k → Fin n → ℂ} (hb : PartsOrthogonal b)
    (φ : Fin k → Fin m → ℂ) {l l' : Fin k} (hl : 0 < action (b l)) (hl' : 0 < action (b l')) :
    contract (occ (joint b φ)) (b l) (b l') = 0 ↔ pair (φ l') (φ l) = 0 := by
  rw [contract_parts hb]
  have h1 : (action (b l) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hl
  have h2 : (action (b l') : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hl'
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero h1 h2)
  · intro h; rw [h, mul_zero]

/-- With zero pairing and unit tags, the observed fibre's data is the sum of the parts' own data,
`M = ∑_λ b_λ b_λ†`, with no cross term. -/
theorem occ_joint_orthonormal (b : Fin k → Fin n → ℂ) {φ : Fin k → Fin m → ℂ}
    (hφ : TagsOrthonormal φ) (i j : Fin n) :
    occ (joint b φ) i j = ∑ l, b l i * star (b l j) := by
  rw [occ_joint]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single l]
  · rw [hφ l l]; simp
  · intro μ _ hμ
    rw [hφ μ l]; simp [hμ]
  · intro h; exact absurd (mem_univ l) h

/-- **Phase blindness.** With zero pairing and unit tags, rephasing the parts separately leaves
the observed fibre's data unchanged: no comparison on the observed fibre alone can see a relative
phase between parts. -/
theorem occ_rephase (α : Fin k → ℝ) (b : Fin k → Fin n → ℂ) {φ : Fin k → Fin m → ℂ}
    (hφ : TagsOrthonormal φ) : occ (joint (rephase α b) φ) = occ (joint b φ) := by
  funext i j
  rw [occ_joint_orthonormal _ hφ, occ_joint_orthonormal _ hφ]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold rephase
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  calc Complex.exp (↑(α l) * Complex.I) * b l i *
        (star (Complex.exp (↑(α l) * Complex.I)) * star (b l j))
      = (Complex.exp (↑(α l) * Complex.I) * star (Complex.exp (↑(α l) * Complex.I))) *
          (b l i * star (b l j)) := by ring
    _ = b l i * star (b l j) := by rw [exp_real_mul_I_mul_star, one_mul]

/-- **A nonzero pairing lets the observed fibre see a relative phase.** For two occupied
orthogonal parts `l ≠ l'`, if the photon's two outcomes have nonzero pairing, turning the phase of
part `l'` through `π` changes the observed fibre's data. -/
theorem occ_sees_relative_sign {b : Fin k → Fin n → ℂ} (hb : PartsOrthogonal b)
    (φ : Fin k → Fin m → ℂ) {l l' : Fin k} (hll' : l ≠ l') (hl : 0 < action (b l))
    (hl' : 0 < action (b l')) (hc : pair (φ l') (φ l) ≠ 0) :
    occ (joint (rephase (Pi.single l' Real.pi) b) φ) ≠ occ (joint b φ) := by
  intro heq
  set b'' := rephase (Pi.single l' Real.pi) b with hb''
  have hb''l : b'' l = b l := by
    rw [hb'']
    simp [rephase, Pi.single_eq_of_ne hll']
  have hb''l' : b'' l' = (-1 : ℂ) • b l' := by
    rw [hb'']
    simp [rephase, Complex.exp_pi_mul_I]
  have hnew := contract_parts (rephase_orthogonal hb (Pi.single l' Real.pi)) φ l l'
  rw [← hb'', hb''l, hb''l', contract_smul_right, heq] at hnew
  have haction : action ((-1 : ℂ) • b l') = action (b l') := by
    unfold action; simp
  rw [haction, contract_parts hb] at hnew
  have h1 : (action (b l) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hl
  have h2 : (action (b l') : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hl'
  have hprod : (action (b l) : ℂ) * (action (b l') : ℂ) * pair (φ l') (φ l) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h2) hc
  have h2x : (2 : ℂ) * ((action (b l) : ℂ) * (action (b l') : ℂ) * pair (φ l') (φ l)) = 0 := by
    linear_combination -hnew
  exact hprod ((mul_eq_zero.mp h2x).resolve_left two_ne_zero)

/-- **No single wave on the observed fibre.** With zero pairing and unit tags, once two orthogonal
parts are occupied, no wave `c` on the observed fibre has the observed fibre's data
(`M ≠ c c†` for every `c`). Mathematics on JOINT. -/
theorem no_single_wave {b : Fin k → Fin n → ℂ} (hb : PartsOrthogonal b) {φ : Fin k → Fin m → ℂ}
    (hφ : TagsOrthonormal φ) {l l' : Fin k} (hll' : l ≠ l') (hl : 0 < action (b l))
    (hl' : 0 < action (b l')) :
    ¬ ∃ c : Fin n → ℂ, occ (joint b φ) = fun i j => c i * star (c j) := by
  rintro ⟨c, hc⟩
  have hrank : ∀ u v : Fin n → ℂ, contract (occ (joint b φ)) u v = pair u c * pair c v := by
    intro u v
    rw [hc]
    unfold contract pair
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcross := contract_parts hb φ l l'
  rw [hφ l' l, hrank] at hcross
  simp only [Ne.symm hll', ite_false, mul_zero] at hcross
  have hll := contract_parts hb φ l l
  rw [hφ l l, hrank] at hll
  simp only [ite_true, mul_one] at hll
  have hl'l' := contract_parts hb φ l' l'
  rw [hφ l' l', hrank] at hl'l'
  simp only [ite_true, mul_one] at hl'l'
  have h1 : (action (b l) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hl
  have h2 : (action (b l') : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hl'
  have ha : pair (b l) c ≠ 0 := by
    intro h; rw [h, zero_mul] at hll; exact mul_ne_zero h1 h1 hll.symm
  have hb2 : pair c (b l') ≠ 0 := by
    intro h; rw [h, mul_zero] at hl'l'; exact mul_ne_zero h2 h2 hl'l'.symm
  exact mul_ne_zero ha hb2 hcross

/-- **The canonical potentials add on the parts' separate variables.** With zero pairing and unit
tags, the joint pairing of the joint wave with a joint variation `∑ v_λ ⊗ φ_λ` is the sum of the
parts' own pairings, `∑_λ ⟨b_λ, v_λ⟩`: the form II-granularity gives for independently prepared
separated packets ("the canonical potentials add on their separate variables"). -/
theorem jpair_joint_orthonormal (b v : Fin k → Fin n → ℂ) {φ : Fin k → Fin m → ℂ}
    (hφ : TagsOrthonormal φ) : jpair (joint b φ) (joint v φ) = ∑ l, pair (b l) (v l) := by
  rw [jpair_joint]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single l]
  · rw [hφ l l]; simp
  · intro μ _ hμ
    rw [hφ l μ]; simp [Ne.symm hμ]
  · intro h; exact absurd (mem_univ l) h

theorem jpair_self (Ψ : Fin n × Fin m → ℂ) : jpair Ψ Ψ = (jaction Ψ : ℂ) := by
  unfold jpair jaction
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

/-- **The parts exhaust the action.** With zero pairing and unit tags, the joint wave's action is
the sum of the parts' actions. -/
theorem jaction_joint_orthonormal (b : Fin k → Fin n → ℂ) {φ : Fin k → Fin m → ℂ}
    (hφ : TagsOrthonormal φ) : jaction (joint b φ) = ∑ l, action (b l) := by
  have h := jpair_joint_orthonormal b b hφ
  rw [jpair_self] at h
  simp only [pair_self] at h
  exact_mod_cast h

theorem pair_sum_sum (b c : Fin k → Fin n → ℂ) :
    pair (∑ l, b l) (∑ l', c l') = ∑ l, ∑ l', pair (b l) (c l') := by
  unfold pair
  simp only [Finset.sum_apply, star_sum, Finset.sum_mul_sum]
  exact sum_swap3 _

/-- The action of a sum of orthogonal parts is the sum of their actions: the overlap keeps the
observed wave's action. -/
theorem action_sum_of_orthogonal {b : Fin k → Fin n → ℂ} (hb : PartsOrthogonal b) :
    action (∑ l, b l) = ∑ l, action (b l) := by
  have h := pair_sum_sum b b
  rw [pair_self] at h
  have h2 : ∑ l, ∑ l', pair (b l) (b l') = ∑ l, pair (b l) (b l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single l]
    · intro μ _ hμ; exact hb l μ (Ne.symm hμ)
    · intro h; exact absurd (mem_univ l) h
  rw [h2] at h
  simp only [pair_self] at h
  exact_mod_cast h

/-- **Without a distinguishing photon** (one common unit tag for every part), the observed fibre's
data is that of the one wave `∑_λ b_λ`. -/
theorem occ_common_tag (b : Fin k → Fin n → ℂ) (φ₀ : Fin m → ℂ) (hφ₀ : pair φ₀ φ₀ = 1)
    (i j : Fin n) :
    occ (joint b (fun _ => φ₀)) i j = (∑ l, b l i) * star (∑ l, b l j) := by
  rw [occ_joint, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [hφ₀, mul_one]

/-- Zero pairing from disjoint support (II-geometry, MS A4/A7 as stated there): photon outcomes
with disjoint supports and unit norms are orthonormal tags. -/
theorem tagsOrthonormal_of_disjoint {φ : Fin k → Fin m → ℂ} (hnorm : ∀ l, pair (φ l) (φ l) = 1)
    (hdisj : ∀ l l', l ≠ l' → ∀ r, φ l r = 0 ∨ φ l' r = 0) : TagsOrthonormal φ := by
  intro l l'
  split_ifs with h
  · subst h; exact hnorm l
  · exact pair_eq_zero_of_disjoint_support _ _ (hdisj l l' h)

end CollapseFromObservation
