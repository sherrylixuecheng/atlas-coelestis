import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs

/-!
# MD-14 · Umbrella-sampling reweighting on a finite state space

Torrie and Valleau (1977) sample a *biased* canonical ensemble whose energy is `U + W`, where
`U` is the physical energy and `W` is an added umbrella (bias) potential, and then recover the
averages of the physical ensemble by reweighting each sampled state with `exp (β W)`.

**Setting.** `X` is a nonempty finite set of microstates, `U W : X → ℝ` are arbitrary real
energies, `β > 0` is the inverse temperature (`k_B = 1`). The canonical ensemble, partition
function `Z` and Helmholtz free energy `F = -(1/β) log Z` are those of FormalChem's
`ChemPaperLib.StatisticalMechanics.BoltzmannGibbs` (catalogue entry SM-01). The canonical
average of an observable `A` under energy `E` is `⟨A⟩_E = ∑ₓ p_E(x) A(x)`.

**Results.**
* `umbrella_reweighting_average` (MD-14.1): for every observable `A`,
  `⟨A⟩_U = ⟨A e^{βW}⟩_{U+W} / ⟨e^{βW}⟩_{U+W}`.
* `umbrella_freeEnergy_shift` (MD-14.2): `F_U - F_{U+W} = -(1/β) log ⟨e^{βW}⟩_{U+W}`.
* `umbrella_bin_unbias` (MD-14.3): if the bias depends only on a reaction coordinate
  `ξ : X → Ξ`, i.e. `W = w ∘ ξ`, the unbiased probability of the bin `ξ = b` (the fibre of `ξ`)
  is `p_U(b) = p_{U+W}(b) e^{βw(b)} / ⟨e^{βW}⟩_{U+W}`.
* `umbrella_bin_unbias_histogram` (MD-14.4): for finite `Ξ` the normaliser is the biased
  histogram itself, `p_U(b) = p_{U+W}(b) e^{βw(b)} / ∑_{b'} p_{U+W}(b') e^{βw(b')}`. This is
  the unbiasing step applied to each umbrella window.

**Proof sketch.** `p_{U+W}(x) e^{βW(x)} = p_U(x) · Z_U / Z_{U+W}`; summing gives
`⟨e^{βW}⟩_{U+W} = Z_U / Z_{U+W}`, and every claim follows by cancelling this constant.

**Not covered.** Continuous configuration spaces and integrals, sampling and statistical error,
the overlap requirement between windows, and the combination of several windows (WHAM,
MBAR, or matching of free-energy offsets between windows) are outside this file.
-/

namespace Coelestis.ClassicalDynamics

open scoped BigOperators
open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs

variable {X : Type*} [Fintype X] [Nonempty X]

/-- Canonical average `⟨A⟩_E = ∑ₓ p_E(x) A(x)` with FormalChem's Boltzmann probabilities. -/
noncomputable def canonicalAverage (β : ℝ) (E A : X → ℝ) : ℝ :=
  ∑ x, boltz β E x * A x

/-- Canonical probability that the reaction coordinate `ξ` takes the value `b`. -/
noncomputable def binProbability {Ξ : Type*} [DecidableEq Ξ] (β : ℝ) (E : X → ℝ)
    (ξ : X → Ξ) (b : Ξ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => ξ x = b), boltz β E x

/-- Biased weight times the reweighting factor is the unbiased weight times `Z_U / Z_{U+W}`. -/
private theorem boltz_bias_mul_exp {β : ℝ} (hβ : 0 < β) (U W : X → ℝ) (x : X) :
    boltz β (U + W) x * Real.exp (β * W x) = boltz β U x * (Z β U / Z β (U + W)) := by
  have hZU := (Z_pos β U hβ).ne'
  have hZUW := (Z_pos β (U + W) hβ).ne'
  have hExp : Real.exp (-(β * (U + W) x)) * Real.exp (β * W x) = Real.exp (-(β * U x)) := by
    rw [← Real.exp_add, Pi.add_apply]
    congr 1
    ring
  simp only [boltz]
  field_simp
  rw [hExp]

/-- The biased average of the reweighting factor is the partition-function ratio. -/
private theorem average_exp_bias {β : ℝ} (hβ : 0 < β) (U W : X → ℝ) :
    canonicalAverage β (U + W) (fun x => Real.exp (β * W x)) = Z β U / Z β (U + W) := by
  simp only [canonicalAverage, boltz_bias_mul_exp hβ, ← Finset.sum_mul, boltz_sum_one β U hβ,
    one_mul]

/-- **MD-14.1.** Unbiased canonical averages from the biased ensemble of `U + W`. -/
theorem umbrella_reweighting_average {β : ℝ} (hβ : 0 < β) (U W A : X → ℝ) :
    canonicalAverage β U A =
      canonicalAverage β (U + W) (fun x => A x * Real.exp (β * W x)) /
        canonicalAverage β (U + W) (fun x => Real.exp (β * W x)) := by
  have hratio : Z β U / Z β (U + W) ≠ 0 :=
    (div_pos (Z_pos β U hβ) (Z_pos β (U + W) hβ)).ne'
  have hnum : canonicalAverage β (U + W) (fun x => A x * Real.exp (β * W x)) =
      canonicalAverage β U A * (Z β U / Z β (U + W)) := by
    simp only [canonicalAverage, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← mul_assoc, mul_right_comm, boltz_bias_mul_exp hβ]
    ring
  rw [hnum, average_exp_bias hβ, mul_div_cancel_right₀ _ hratio]

/-- **MD-14.2.** Free-energy shift between the unbiased and the biased ensemble. -/
theorem umbrella_freeEnergy_shift {β : ℝ} (hβ : 0 < β) (U W : X → ℝ) :
    freeEnergy β U - freeEnergy β (U + W) =
      -(1 / β) * Real.log (canonicalAverage β (U + W) (fun x => Real.exp (β * W x))) := by
  rw [average_exp_bias hβ, Real.log_div (Z_pos β U hβ).ne' (Z_pos β (U + W) hβ).ne',
    freeEnergy, freeEnergy]
  ring

/-- **MD-14.3.** Unbiasing a reaction-coordinate bin when the bias depends only on `ξ`. -/
theorem umbrella_bin_unbias {Ξ : Type*} [DecidableEq Ξ] {β : ℝ} (hβ : 0 < β)
    (U : X → ℝ) (ξ : X → Ξ) (w : Ξ → ℝ) (b : Ξ) :
    binProbability β U ξ b =
      binProbability β (U + fun x => w (ξ x)) ξ b * Real.exp (β * w b) /
        canonicalAverage β (U + fun x => w (ξ x)) (fun x => Real.exp (β * w (ξ x))) := by
  have hratio : Z β U / Z β (U + fun x => w (ξ x)) ≠ 0 :=
    (div_pos (Z_pos β U hβ) (Z_pos β _ hβ)).ne'
  have hnum : binProbability β (U + fun x => w (ξ x)) ξ b * Real.exp (β * w b) =
      binProbability β U ξ b * (Z β U / Z β (U + fun x => w (ξ x))) := by
    simp only [binProbability, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [(Finset.mem_filter.mp hx).2.symm]
    exact boltz_bias_mul_exp hβ U (fun x => w (ξ x)) x
  rw [hnum, average_exp_bias hβ, mul_div_cancel_right₀ _ hratio]

/-- **MD-14.4.** For a finite reaction-coordinate range the normaliser is the reweighted
biased histogram: `p_U(b) = p_{U+W}(b) e^{βw(b)} / ∑_{b'} p_{U+W}(b') e^{βw(b')}`. -/
theorem umbrella_bin_unbias_histogram {Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ] {β : ℝ}
    (hβ : 0 < β) (U : X → ℝ) (ξ : X → Ξ) (w : Ξ → ℝ) (b : Ξ) :
    binProbability β U ξ b =
      binProbability β (U + fun x => w (ξ x)) ξ b * Real.exp (β * w b) /
        ∑ b', binProbability β (U + fun x => w (ξ x)) ξ b' * Real.exp (β * w b') := by
  have hsum : ∑ b', binProbability β (U + fun x => w (ξ x)) ξ b' * Real.exp (β * w b') =
      canonicalAverage β (U + fun x => w (ξ x)) (fun x => Real.exp (β * w (ξ x))) := by
    simp only [binProbability, canonicalAverage, Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ ξ]
    refine Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun x hx => ?_))
    rw [(Finset.mem_filter.mp hx).2]
  rw [hsum]
  exact umbrella_bin_unbias hβ U ξ w b

end Coelestis.ClassicalDynamics
