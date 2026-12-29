import CoelestisStatements.NuclearPhysics.BetheBlochOscillator

/-!
# NP-20 · Soft Bethe loss from the first-Born oscillator response

Theory: Bethe's soft-collision stopping law. In the first Born approximation a heavy projectile
transfers energy `E_i` to level `i` of the absorber with momentum transfer `q` and recoil energy
`Q = ‖q‖²/(2m)`. The cross section per unit `Q` is the Rutherford kernel `(P/2)/Q²` times the
squared inelastic form factor `|F_i(Q)|²`; weighting by `E_i` gives the energy loss. In the
Bethe (dipole) region the generalized oscillator strength `(E_i/Q)|F_i(Q)|²` equals the optical
strength `w_i`, so `|F_i(Q)|² = w_i Q / E_i`.

Setting and assumptions: finite set of levels with `E_i > 0`, `Σ w_i = 1`; momentum transfers in a
real inner-product space `V`; projectile velocity `v ≠ 0`; electron mass `m > 0`. The projectile
is heavy, so energy conservation reads `E_i = ⟪q, v⟫` (the recoil `‖q‖²/2M` of the projectile is
dropped). The lower integration limit `Q_min,i` is required to be the least kinematically allowed
recoil energy, and the dipole form `|F_i(Q)|² = w_i Q / E_i` is assumed on `[Q_min,i, cutoff]`.
The spin-zero suppression below the cutoff is the spin term of the same free-electron kernel that
NP-20.1 integrates above it.

Version: this replaces, in NP-20.3–NP-20.5, the model input `∫_{E_i²/R_L}^{c} dQ/Q` by the Born
response with Rutherford kernel and dipole form factor, its lower limit by the kinematic minimum
`E_i²/(2m‖v‖²)` (so `R_L = 2m‖v‖²`, i.e. `2mₑc²β²` for `‖v‖ = βc`), and the constant `1/W`
integrand of the soft spin correction by the spin term of `betheHardTransfer`.

Proof sketch: Cauchy–Schwarz gives `E² ≤ ‖q‖²‖v‖²`, attained at `q = (E/‖v‖²) v`; hence
`Q_min = E²/(2m‖v‖²)`. On the soft range `E_i (P/2)(w_i Q/E_i)/Q² = (P/2) w_i/Q`. The spin term of
`T · betheHardTransfer` minus the Rutherford part is `-(P/2)β²/W` for `T > 0`. Then apply NP-20.5.

Not covered: the transverse (virtual-photon) term `(P/2)(ln γ² - β²)` stays an explicit model
term (Fano 1963); the dipole form of the form factor on the soft range and the normalization
`Σ w_i = 1` (Thomas–Reiche–Kuhn) are assumptions; projectile recoil, density, shell, Barkas and
higher Born corrections are outside the model.

Catalogue id: NP-20 (proposed NP-20.6–NP-20.8). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open scoped BigOperators Interval RealInnerProductSpace

/-- First-Born energy loss below the cutoff: level `i` with excitation energy `E_i`, squared
inelastic form factor `formSq i Q` and Rutherford kernel `(P/2)/Q²`, integrated in the recoil
energy `Q` from `qMin i` to the cutoff. -/
noncomputable def betheBornSoftLoss {ι : Type*} [Fintype ι]
    (prefactor cutoff : ℝ) (energy qMin : ι → ℝ) (formSq : ι → ℝ → ℝ) : ℝ :=
  ∑ i, energy i * ∫ Q in (qMin i)..cutoff, prefactor / 2 * formSq i Q / Q ^ 2

/-- Heavy-projectile kinematics: the least recoil energy `‖q‖²/(2m)` compatible with energy
transfer `E = ⟪q, v⟫` is `E²/(2m‖v‖²)`. -/
theorem bethe_min_recoil_isLeast {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : V) (mass E : ℝ) (hv : v ≠ 0) (hMass : 0 < mass) :
    IsLeast {Q : ℝ | ∃ q : V, ⟪q, v⟫ = E ∧ Q = ‖q‖ ^ 2 / (2 * mass)}
      (E ^ 2 / (2 * mass * ‖v‖ ^ 2)) := by
  sorry

/-- In the dipole region the energy-weighted Born response is the longitudinal oscillator law,
with lower limits the kinematic minima `E_i²/(2m‖v‖²)`. -/
theorem bethe_born_soft_loss_eq_longitudinal {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (weight energy qMin : ι → ℝ) (formSq : ι → ℝ → ℝ) (v : V)
    (prefactor mass cutoff : ℝ)
    (hEnergy : ∀ i, 0 < energy i) (hv : v ≠ 0) (hMass : 0 < mass) (hCutoff : 0 < cutoff)
    (hQMin : ∀ i, IsLeast {Q : ℝ | ∃ q : V, ⟪q, v⟫ = energy i ∧ Q = ‖q‖ ^ 2 / (2 * mass)}
      (qMin i))
    (hDipole : ∀ i, ∀ Q ∈ Set.uIcc (qMin i) cutoff, formSq i Q = weight i * Q / energy i) :
    betheBornSoftLoss prefactor cutoff energy qMin formSq =
      betheLongitudinalSoft prefactor (2 * mass * ‖v‖ ^ 2) cutoff weight energy := by
  sorry

/-- The spin term of the free-electron kernel below the cutoff is the soft spin correction. -/
theorem bethe_soft_spin_of_kernel (prefactor beta transferMax cutoff : ℝ) (hCutoff : 0 ≤ cutoff) :
    (∫ T in (0 : ℝ)..cutoff,
        T * (betheHardTransfer prefactor beta transferMax T - prefactor / 2 / T ^ 2)) =
      betheSoftSpinCorrection prefactor beta transferMax cutoff := by
  sorry

/-- Uncorrected Bethe–Bloch mass stopping power from the first-Born oscillator response: the
soft longitudinal loss comes from the Rutherford kernel and dipole form factors with kinematic
lower limits, and the soft spin correction from the free-electron kernel. -/
theorem bethe_bloch_mass_stopping_of_born_dipole {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (weight energy qMin : ι → ℝ) (formSq : ι → ℝ → ℝ) (v : V)
    (K z Z A beta mass gammaSq transferMax cutoff : ℝ)
    (hWeightSum : ∑ i, weight i = 1) (hEnergy : ∀ i, 0 < energy i)
    (hv : v ≠ 0) (hMass : 0 < mass) (hGammaSq : 0 < gammaSq)
    (hCutoff : 0 < cutoff) (hRange : cutoff ≤ transferMax)
    (hQMin : ∀ i, IsLeast {Q : ℝ | ∃ q : V, ⟪q, v⟫ = energy i ∧ Q = ‖q‖ ^ 2 / (2 * mass)}
      (qMin i))
    (hDipole : ∀ i, ∀ Q ∈ Set.uIcc (qMin i) cutoff, formSq i Q = weight i * Q / energy i) :
    (betheBornSoftLoss (betheMassPrefactor K z Z A beta) cutoff energy qMin formSq +
        betheMassPrefactor K z Z A beta / 2 * (Real.log gammaSq - beta ^ 2) +
        ∫ T in (0 : ℝ)..cutoff,
          T * (betheHardTransfer (betheMassPrefactor K z Z A beta) beta transferMax T -
            betheMassPrefactor K z Z A beta / 2 / T ^ 2)) +
      (∫ T in cutoff..transferMax,
        T * betheHardTransfer (betheMassPrefactor K z Z A beta) beta transferMax T) =
      betheMassPrefactor K z Z A beta *
        (Real.log (2 * mass * ‖v‖ ^ 2 * gammaSq * transferMax /
          betheMeanExcitation weight energy ^ 2) / 2 - beta ^ 2) := by
  sorry

end Coelestis.NuclearPhysics
