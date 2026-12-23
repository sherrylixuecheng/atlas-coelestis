import Coelestis.DefectsDiffusion.Darken
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# CE-27 · Maxwell–Stefan multicomponent diffusion, molar-average frame

An isothermal, isobaric mixture of `n ≥ 2` species has mole fractions `xᵢ > 0` with
`∑ xᵢ = 1`, total molar concentration `c_t > 0`, and Maxwell–Stefan diffusivities
`Đᵢⱼ = Đⱼᵢ > 0` for `i ≠ j` (written `D i j`; the diagonal `D i i` never enters). The diffusion
fluxes `Jᵢ` are molar fluxes relative to the **molar-average velocity**, so `∑ Jᵢ = 0`; this
reference frame is fixed by the project owner and is the hypothesis `∑ i, J i = 0` below. The
driving forces `dᵢ` are inputs (for an ideal mixture `dᵢ = ∇xᵢ`). The Maxwell–Stefan equations
are `dᵢ = (L J)ᵢ` with the linear operator

`(L J)ᵢ = ∑_{j ≠ i} (xᵢ Jⱼ − xⱼ Jᵢ) / (c_t Đᵢⱼ)`  (`msOperator`).

**Results.**
* `msOperator_sum_eq_zero`: `∑ᵢ (L J)ᵢ = 0` for every `J` (symmetric `Đ`), so `∑ dᵢ = 0` is
  necessary for a solution.
* `msOperator_dissipation`: `∑ᵢ (Jᵢ/xᵢ)(L J)ᵢ = −(1/(2c_t)) ∑_{i ≠ j} xᵢxⱼ(Jᵢ/xᵢ − Jⱼ/xⱼ)²/Đᵢⱼ`,
  and `msOperator_dissipation_nonpos`: this is `≤ 0` for `c_t > 0`, `Đᵢⱼ > 0`.
* `msOperator_eq_zero_iff`: `L J = 0` if and only if `J` is a multiple of `x` (`ker L = span x`).
* `msOperator_existsUnique`: for every `d` with `∑ dᵢ = 0` there is exactly one `J` with
  `∑ Jᵢ = 0` and `L J = d`.
* `msOperator_binary`: for `n = 2`, `J₁ = −c_t Đ₁₂ d₁`; `maxwellStefan_binary_fick`: with the
  ideal driving force `dᵢ = ∂xᵢ/∂z` along a line and constant `c_t`, this is CE-06's Fick flux
  (DD-07 `intrinsicFlux`) of `c₁ = c_t x₁` with `D = Đ₁₂`.

Proof sketch. The summand `(xᵢJⱼ − xⱼJᵢ)/(c_tĐᵢⱼ)` is antisymmetric in `(i, j)` for symmetric `Đ`,
so the double sum vanishes; weighting by `uᵢ = Jᵢ/xᵢ` and symmetrizing gives the dissipation
identity. A zero dissipation forces `uᵢ = uⱼ`, so `ker L = span x`. `L` maps the hyperplane
`{∑ J = 0}` into itself, injectively because `∑ x = 1 ≠ 0`; an injective endomorphism of a
finite-dimensional space is surjective (Mathlib `LinearMap.injective_iff_surjective`).

Not covered: the derivation of `dᵢ` from non-ideal activities (here `d` is an input), the
mass-average and other reference frames, a closed form of the generalized Fick matrix for
`n ≥ 3`, spatially varying `c_t`, and the transport PDE for the composition.

Sources: J. C. Maxwell, Phil. Trans. R. Soc. 157, 49–88 (1867), doi:10.1098/rstl.1867.0004;
R. Krishna and J. A. Wesselingh, Chem. Eng. Sci. 52, 861–911 (1997),
doi:10.1016/S0009-2509(96)00458-7.

Catalogue id: CE-?? (proposed extension of CE-06; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open Coelestis.DefectsDiffusion

/-- The Maxwell–Stefan operator `(L J)ᵢ = ∑_{j ≠ i} (xᵢ Jⱼ − xⱼ Jᵢ) / (c_t Đᵢⱼ)` for total
concentration `ct`, Maxwell–Stefan diffusivities `D` and mole fractions `x`. -/
noncomputable def msOperator {n : ℕ} (ct : ℝ) (D : Fin n → Fin n → ℝ) (x J : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (x i * J j - x j * J i) / (ct * D i j)

/-- The diagonal term of the Maxwell–Stefan sum vanishes, so the sum may run over all `j`. -/
theorem msOperator_apply_eq_sum {n : ℕ} (ct : ℝ) (D : Fin n → Fin n → ℝ) (x J : Fin n → ℝ)
    (i : Fin n) :
    msOperator ct D x J i = ∑ j, (x i * J j - x j * J i) / (ct * D i j) := by
  unfold msOperator
  exact Finset.sum_erase _ (by simp)

/-- Symmetrization of a double sum: if `A i j + A j i = C i j` then `2 ∑ A = ∑ C`. -/
private lemma two_mul_double_sum {n : ℕ} (A C : Fin n → Fin n → ℝ)
    (hAC : ∀ i j, A i j + A j i = C i j) :
    2 * ∑ i, ∑ j, A i j = ∑ i, ∑ j, C i j := by
  have h1 : ∑ i, ∑ j, A i j = ∑ i, ∑ j, A j i := Finset.sum_comm
  calc 2 * ∑ i, ∑ j, A i j = ∑ i, ∑ j, A i j + ∑ i, ∑ j, A j i := by rw [← h1]; ring
    _ = ∑ i, ∑ j, (A i j + A j i) := by simp only [Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, C i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hAC i j

/-- (i) The Maxwell–Stefan operator has zero total: `∑ᵢ (L J)ᵢ = 0` for symmetric diffusivities.
Hence `∑ dᵢ = 0` is necessary for `L J = d`. -/
theorem msOperator_sum_eq_zero {n : ℕ} {ct : ℝ} {D : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hSymm : ∀ i j, D i j = D j i) (J : Fin n → ℝ) :
    ∑ i, msOperator ct D x J i = 0 := by
  simp only [msOperator_apply_eq_sum]
  have key : 2 * ∑ i, ∑ j, (x i * J j - x j * J i) / (ct * D i j) = ∑ i, ∑ j, (0 : ℝ) :=
    two_mul_double_sum _ _ fun i j => by simp only [hSymm j i]; ring
  simp only [Finset.sum_const_zero] at key
  linarith

/-- (ii) Dissipation identity: with `uᵢ = Jᵢ/xᵢ`,
`∑ᵢ uᵢ (L J)ᵢ = −(1/(2c_t)) ∑_{i ≠ j} xᵢ xⱼ (uᵢ − uⱼ)² / Đᵢⱼ`. -/
theorem msOperator_dissipation {n : ℕ} {ct : ℝ} {D : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hSymm : ∀ i j, D i j = D j i) (J : Fin n → ℝ) :
    ∑ i, J i / x i * msOperator ct D x J i =
      -(1 / (2 * ct)) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        x i * x j * (J i / x i - J j / x j) ^ 2 / D i j := by
  obtain ⟨u, rfl⟩ : ∃ u : Fin n → ℝ, J = fun k => x k * u k :=
    ⟨fun k => J k / x k, funext fun k => (mul_div_cancel₀ (J k) (hx k).ne').symm⟩
  have hcancel : ∀ k, x k * u k / x k = u k := fun k => mul_div_cancel_left₀ (u k) (hx k).ne'
  simp only [hcancel]
  have hL : ∑ i, u i * msOperator ct D x (fun k => x k * u k) i =
      ∑ i, ∑ j, u i * ((x i * (x j * u j) - x j * (x i * u i)) / (ct * D i j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [msOperator_apply_eq_sum, Finset.mul_sum]
  have hR : ∀ i, ∑ j ∈ Finset.univ.erase i, x i * x j * (u i - u j) ^ 2 / D i j =
      ∑ j, x i * x j * (u i - u j) ^ 2 / D i j := fun i => Finset.sum_erase _ (by simp)
  rw [hL]
  simp only [hR]
  have key : 2 * ∑ i, ∑ j, u i * ((x i * (x j * u j) - x j * (x i * u i)) / (ct * D i j)) =
      ∑ i, ∑ j, -(1 / ct) * (x i * x j * (u i - u j) ^ 2 / D i j) :=
    two_mul_double_sum _ _ fun i j => by simp only [hSymm j i]; ring
  have hpull : ∑ i, ∑ j, -(1 / ct) * (x i * x j * (u i - u j) ^ 2 / D i j) =
      -(1 / ct) * ∑ i, ∑ j, x i * x j * (u i - u j) ^ 2 / D i j := by
    simp only [Finset.mul_sum]
  have hhalf : -(1 / (2 * ct)) * ∑ i, ∑ j, x i * x j * (u i - u j) ^ 2 / D i j =
      1 / 2 * (-(1 / ct) * ∑ i, ∑ j, x i * x j * (u i - u j) ^ 2 / D i j) := by ring
  linarith

/-- The dissipation sum `∑_{i ≠ j} xᵢ xⱼ (Jᵢ/xᵢ − Jⱼ/xⱼ)² / Đᵢⱼ` is nonnegative. -/
private lemma dissipation_sum_nonneg {n : ℕ} {D : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hD : ∀ i j, i ≠ j → 0 < D i j) (J : Fin n → ℝ) (i : Fin n) :
    ∀ j ∈ Finset.univ.erase i, 0 ≤ x i * x j * (J i / x i - J j / x j) ^ 2 / D i j :=
  fun j hj => div_nonneg (mul_nonneg (mul_nonneg (hx i).le (hx j).le) (sq_nonneg _))
    (hD i j (Finset.ne_of_mem_erase hj).symm).le

/-- (ii, sign) The Maxwell–Stefan dissipation is nonpositive:
`∑ᵢ (Jᵢ/xᵢ)(L J)ᵢ ≤ 0` for `xᵢ > 0`, `c_t > 0` and `Đᵢⱼ = Đⱼᵢ > 0`. -/
theorem msOperator_dissipation_nonpos {n : ℕ} {ct : ℝ} {D : Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hct : 0 < ct) (hD : ∀ i j, i ≠ j → 0 < D i j)
    (hSymm : ∀ i j, D i j = D j i) (J : Fin n → ℝ) :
    ∑ i, J i / x i * msOperator ct D x J i ≤ 0 := by
  rw [msOperator_dissipation hx hSymm J]
  have hS : 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i,
      x i * x j * (J i / x i - J j / x j) ^ 2 / D i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg (dissipation_sum_nonneg hx hD J i)
  have hpos : 0 < 1 / (2 * ct) := by positivity
  nlinarith

/-- (ii, kernel) `L J = 0` if and only if `J = c x` for some scalar `c`: the kernel of the
Maxwell–Stefan operator is the line spanned by the mole fractions. -/
theorem msOperator_eq_zero_iff {n : ℕ} {ct : ℝ} {D : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hct : 0 < ct) (hD : ∀ i j, i ≠ j → 0 < D i j)
    (hSymm : ∀ i j, D i j = D j i) (J : Fin n → ℝ) :
    msOperator ct D x J = 0 ↔ ∃ c : ℝ, J = c • x := by
  constructor
  · intro hL
    have hdiss := msOperator_dissipation (ct := ct) hx hSymm J
    rw [hL] at hdiss
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hdiss
    have hpos : 0 < 1 / (2 * ct) := by positivity
    have hS : ∑ i, ∑ j ∈ Finset.univ.erase i,
        x i * x j * (J i / x i - J j / x j) ^ 2 / D i j = 0 := by
      rcases mul_eq_zero.mp hdiss.symm with h | h
      · exact absurd h (neg_ne_zero.mpr hpos.ne')
      · exact h
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg (dissipation_sum_nonneg hx hD J i)).mp hS
    have hu : ∀ i j, J i / x i = J j / x j := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      · have hterm : x i * x j * (J i / x i - J j / x j) ^ 2 / D i j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (dissipation_sum_nonneg hx hD J i)).mp
            (hrow i (Finset.mem_univ i)) j (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
        rcases div_eq_zero_iff.mp hterm with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact absurd h (hx i).ne'
            · exact absurd h (hx j).ne'
          · exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
        · exact absurd h (hD i j hij).ne'
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨0, funext fun i => i.elim0⟩
    · refine ⟨J ⟨0, hn⟩ / x ⟨0, hn⟩, funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← hu i ⟨0, hn⟩]
      exact (div_mul_cancel₀ (J i) (hx i).ne').symm
  · rintro ⟨c, rfl⟩
    funext i
    rw [Pi.zero_apply, msOperator_apply_eq_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The Maxwell–Stefan operator as a linear map on composition vectors. -/
private noncomputable def msLinear {n : ℕ} (ct : ℝ) (D : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := msOperator ct D x
  map_add' J K := by
    funext i
    simp only [msOperator_apply_eq_sum, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  map_smul' c J := by
    funext i
    simp only [msOperator_apply_eq_sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The hyperplane `{J | ∑ Jᵢ = 0}` of fluxes in the molar-average frame. -/
private def zeroSum (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {J | ∑ i, J i = 0}
  add_mem' := by
    intro a b ha hb
    change ∑ i, (a + b) i = 0
    change ∑ i, a i = 0 at ha
    change ∑ i, b i = 0 at hb
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by
    change ∑ i, (0 : Fin n → ℝ) i = 0
    simp
  smul_mem' := by
    intro c J hJ
    change ∑ i, (c • J) i = 0
    change ∑ i, J i = 0 at hJ
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hJ, mul_zero]

/-- (iii) Unique solvability in the molar-average frame: for mole fractions `xᵢ > 0` summing to
one, `c_t > 0` and `Đᵢⱼ = Đⱼᵢ > 0`, every driving-force vector `d` with `∑ dᵢ = 0` determines
exactly one flux vector `J` with `∑ Jᵢ = 0` and `L J = d`. -/
theorem msOperator_existsUnique {n : ℕ} {ct : ℝ} {D : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hSum : ∑ i, x i = 1) (hct : 0 < ct)
    (hD : ∀ i j, i ≠ j → 0 < D i j) (hSymm : ∀ i j, D i j = D j i)
    (d : Fin n → ℝ) (hd : ∑ i, d i = 0) :
    ∃! J : Fin n → ℝ, ∑ i, J i = 0 ∧ msOperator ct D x J = d := by
  have hmaps : ∀ J ∈ zeroSum n, msLinear ct D x J ∈ zeroSum n := fun J _ => by
    change ∑ i, msOperator ct D x J i = 0
    exact msOperator_sum_eq_zero hSymm J
  let f : zeroSum n →ₗ[ℝ] zeroSum n := (msLinear ct D x).restrict hmaps
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hLv : msOperator ct D x v.1 = 0 := congrArg Subtype.val hv
    obtain ⟨c, hc⟩ := (msOperator_eq_zero_iff hx hct hD hSymm v.1).mp hLv
    have hv0 : ∑ i, v.1 i = 0 := v.2
    rw [hc] at hv0
    have hc0 : c = 0 := by
      simpa [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hSum] using hv0
    apply Subtype.ext
    simp [hc, hc0]
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨d, hd⟩
  refine ⟨v.1, ⟨v.2, congrArg Subtype.val hv⟩, ?_⟩
  rintro K ⟨hK0, hKL⟩
  have hfK : f ⟨K, hK0⟩ = f v := by
    apply Subtype.ext
    change msOperator ct D x K = msOperator ct D x v.1
    rw [hKL]
    exact (congrArg Subtype.val hv).symm
  exact congrArg Subtype.val (hinj hfK)

/-- (iv) Binary mixture: for `n = 2` in the molar-average frame (`J₁ + J₂ = 0`) with
`x₁ + x₂ = 1`, the Maxwell–Stefan equation gives `J₁ = −c_t Đ₁₂ d₁`. -/
theorem msOperator_binary {ct : ℝ} {D : Fin 2 → Fin 2 → ℝ} {x J d : Fin 2 → ℝ}
    (hct : 0 < ct) (hD : 0 < D 0 1) (hSum : ∑ i, x i = 1) (hJ : ∑ i, J i = 0)
    (hMS : msOperator ct D x J = d) :
    J 0 = -(ct * D 0 1 * d 0) := by
  have h0 := congrFun hMS 0
  rw [msOperator_apply_eq_sum, Fin.sum_univ_two] at h0
  rw [Fin.sum_univ_two] at hSum hJ
  have hJ1 : J 1 = -J 0 := by linarith
  have hx1 : x 1 = 1 - x 0 := by linarith
  have hnum : x 0 * J 1 - x 1 * J 0 = -J 0 := by rw [hJ1, hx1]; ring
  rw [hnum, sub_self, zero_div, zero_add] at h0
  have hk : ct * D 0 1 ≠ 0 := (mul_pos hct hD).ne'
  have hd0 : d 0 * (ct * D 0 1) = -J 0 := by rw [← h0]; exact div_mul_cancel₀ (-J 0) hk
  linear_combination hd0

/-- (iv, Fick limit) Along a line `z`, a binary mixture with constant `c_t > 0` and `Đ₁₂ > 0`,
molar-average fluxes and the ideal driving force `dᵢ = ∂xᵢ/∂z` has the flux of species 1 equal
to CE-06's Fick flux (DD-07 `intrinsicFlux`) of `c₁ = c_t x₁` with `D = Đ₁₂`. -/
theorem maxwellStefan_binary_fick {ct D12 : ℝ} (hct : 0 < ct) (hD : 0 < D12)
    (x J : ℝ → Fin 2 → ℝ) (hSum : ∀ z, ∑ i, x z i = 1) (hJ : ∀ z, ∑ i, J z i = 0)
    (hMS : ∀ z, msOperator ct (fun _ _ => D12) (x z) (J z) = fun i => deriv (fun w => x w i) z) :
    (fun z => J z 0) = intrinsicFlux (fun _ => D12) (fun z => ct * x z 0) := by
  funext z
  have h := msOperator_binary (D := fun _ _ => D12) hct hD (hSum z) (hJ z) (hMS z)
  rw [intrinsicFlux, deriv_const_mul_field]
  simp only [h]
  ring

end Coelestis.ChemicalEngineering
