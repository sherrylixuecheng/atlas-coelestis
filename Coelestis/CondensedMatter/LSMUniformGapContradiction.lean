import Coelestis.CondensedMatter.LSMTwistEnergy

/-!
# CD-09 · No uniform positive gap along the LSM sequence

The twist-energy estimate is often stated as a dichotomy between a
non-simple ground state and a vanishing excitation gap.  This module records
the direct contradiction form: once the two trial-state variational bounds
hold, a positive lower bound on every finite-ring gap is impossible.
-/

set_option autoImplicit false
open Filter Set
namespace Coelestis.CondensedMatter

 theorem lsm_no_uniform_positive_gap {gap : ℕ → ℝ} {B : ℝ}
    {c s : ∀ N, Fin N → ℝ} (hb : ∀ N j, |c N j| ≤ B)
    (hg : ∀ N, 0 ≤ gap N)
    (hvar : ∀ N : ℕ, 0 < N → ∀ θ : ℝ, |θ| = 2 * Real.pi / N →
      gap N ≤ twistExchange (c N) (s N) θ - twistExchange (c N) (s N) 0)
    {ε : ℝ} (hε : 0 < ε) (hgap : ∀ N, ε ≤ gap N) : False := by
  have hlim : Tendsto gap atTop (𝓝 0) :=
    lsm_gap_tendsto_zero gap B c s hb hg hvar
  have hlt : ∀ᶠ N in atTop, gap N < ε := by
    have : ε / 2 > 0 := by linarith
    have hev : ∀ᶠ N in atTop, gap N ∈ Set.Ioo (-(ε / 2)) (ε / 2) :=
      (Metric.tendsto_nhds_iff.1 hlim (ε / 2) this).1
    filter_upwards [hev] with N hN
    linarith [hN.2]
  filter_upwards [hlt] with N hN
  exact (not_lt_of_ge (hgap N)) hN

end Coelestis.CondensedMatter
