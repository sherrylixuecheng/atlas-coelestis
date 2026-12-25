import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
import ChemPaperLib.Kinetics.ArrheniusLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# RT-03 · Tolman's finite-state activation-energy identity (proof)

Finitely many reactant states have fixed real energies E_i and fixed real microscopic
rates r_i. Boltzmann populations are assumed: the canonical distribution and its mean
energy are reused from FormalChem's BoltzmannGibbs (SM-01). Nonnegative rates and at
least one positive rate make the thermal rate strictly positive. The energies and
microscopic rates are independent of temperature; this is enforced by their types.

The exact logarithmic slope with respect to inverse temperature is the canonical mean
energy minus the rate-weighted reacting mean energy. For beta = 1/(kB*T), kB,T > 0,
the chain rule gives the operational activation energy kB*T^2*d(log k)/dT as reacting
mean energy minus reactant mean energy. The beta identity also holds for arbitrary real
beta, although only positive beta is used in the temperature formulation.

Proof sketch: differentiate finite weighted sums of exponentials; quotient and logarithm
rules give the difference of normalized energy moments; apply the chain rule.

RT-03.4 (Arrhenius law, RT-01) integrates the operational definition: a positive rate
constant k(T) on T > 0 has a temperature-independent activation energy, R*T^2*d(log k)/dT = Ea
for every T > 0, exactly when k(T) = A*exp(-Ea/(R*T)) for some A > 0, with FormalChem's
`ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius`. Proof sketch: log k + Ea/(R*T) has zero
derivative on the connected open half-line, so it is a constant log A; conversely
differentiate log A - Ea/(R*T).

Not covered: deriving canonical equilibration from dynamics, temperature-dependent
microscopic rates, depletion of reactive states, continuous energy spectra, quantum
coherence, or converting from per-particle to molar energy. No barrier model is assumed.
The title and physical interpretation match catalog/explain/17_RateTheory/RT-03.md.
Reference: Tolman, JACS 42 (1920) 2506–2528, doi:10.1021/ja01457a008 (existing catalogue
reference); modern discussion: Activation Energies and Beyond, doi:10.1021/acs.jpca.9b03967.
Human scientific review and the sandboxed comparator are pending.
-/

namespace Coelestis.RateTheory
open scoped BigOperators
open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Canonical average of the temperature-independent microscopic rates. -/
noncomputable def thermalRate (E r : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i, boltz β E i * r i

/-- Mean state energy weighted by each state's contribution to the reaction flux. -/
noncomputable def reactingMeanEnergy (E r : ι → ℝ) (β : ℝ) : ℝ :=
  (∑ i, boltz β E i * r i * E i) / thermalRate E r β

omit [Nonempty ι] in
private theorem thermalRate_eq (E r : ι → ℝ) (β : ℝ) :
    thermalRate E r β =
      (∑ i, r i * Real.exp (-(β * E i))) / ∑ i, Real.exp (-(β * E i)) := by
  simp only [thermalRate, boltz, Z, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Nonempty ι] in
private theorem weightedSum_hasDerivAt (E w : ι → ℝ) (β : ℝ) :
    HasDerivAt (fun b => ∑ i, w i * Real.exp (-(b * E i)))
      (-(∑ i, E i * (w i * Real.exp (-(β * E i))))) β := by
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((((hasDerivAt_id β).mul_const (E i)).neg.exp).const_mul (w i)))).congr_deriv
  simp only [id_eq, one_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp
  ring

omit [Nonempty ι] in
/-- A nonnegative microscopic rate with an active state has a positive thermal rate. -/
theorem thermalRate_pos (E r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hactive : ∃ i, 0 < r i) (β : ℝ) : 0 < thermalRate E r β := by
  obtain ⟨i, hi⟩ := hactive
  have hnum : 0 < ∑ j, r j * Real.exp (-(β * E j)) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hr j) (Real.exp_pos _).le)
      ⟨i, Finset.mem_univ i, mul_pos hi (Real.exp_pos _)⟩
  have hden : 0 < ∑ j, Real.exp (-(β * E j)) :=
    Finset.sum_pos' (fun j _ => (Real.exp_pos _).le)
      ⟨i, Finset.mem_univ i, Real.exp_pos _⟩
  rw [thermalRate_eq]
  exact div_pos hnum hden

/-- Tolman identity for the exact inverse-temperature logarithmic slope. -/
theorem tolman_logRate_hasDerivAt (E r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hactive : ∃ i, 0 < r i) (β : ℝ) :
    HasDerivAt (fun b => Real.log (thermalRate E r b))
      (meanE β E - reactingMeanEnergy E r β) β := by
  obtain ⟨i, hi⟩ := hactive
  have hnum : 0 < ∑ j, r j * Real.exp (-(β * E j)) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hr j) (Real.exp_pos _).le)
      ⟨i, Finset.mem_univ i, mul_pos hi (Real.exp_pos _)⟩
  have hden : 0 < ∑ j, Real.exp (-(β * E j)) :=
    Finset.sum_pos' (fun j _ => (Real.exp_pos _).le)
      ⟨i, Finset.mem_univ i, Real.exp_pos _⟩
  have hd := weightedSum_hasDerivAt E (fun _ => 1) β
  simp only [one_mul] at hd
  have hquot := (weightedSum_hasDerivAt E r β).div hd hden.ne'
  have hlog := hquot.log (ne_of_gt (div_pos hnum hden))
  simp only [Pi.div_apply] at hlog
  simp_rw [← thermalRate_eq] at hlog
  convert hlog using 1
  simp only [meanE, reactingMeanEnergy, thermalRate_eq, boltz, Z,
    div_mul_eq_mul_div, ← Finset.sum_div]
  change _ = ((-(∑ i, E i * (r i * Real.exp (-(β * E i))))) *
    (∑ i, Real.exp (-(β * E i))) - (∑ i, r i * Real.exp (-(β * E i))) *
    (-(∑ i, E i * Real.exp (-(β * E i))))) /
    (∑ i, Real.exp (-(β * E i))) ^ 2 /
    ((∑ i, r i * Real.exp (-(β * E i))) / ∑ i, Real.exp (-(β * E i)))
  simp only [mul_comm (Real.exp _) (r _), mul_assoc]
  field_simp [hnum.ne', hden.ne']
  simp only [mul_comm, mul_assoc]
  ring

/-- Operational activation energy per particle at positive physical temperature. -/
theorem tolman_activationEnergy (E r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hactive : ∃ i, 0 < r i) (kB T : ℝ) (hkB : 0 < kB) (hT : 0 < T) :
    kB * T ^ 2 * deriv (fun t => Real.log (thermalRate E r (1 / (kB * t)))) T =
      reactingMeanEnergy E r (1 / (kB * T)) - meanE (1 / (kB * T)) E := by
  have hprod : kB * T ≠ 0 := (mul_pos hkB hT).ne'
  have hb : HasDerivAt (fun t => 1 / (kB * t)) (-kB / (kB * T) ^ 2) T := by
    simpa only [one_div, mul_one, id_eq] using
      (((hasDerivAt_id T).const_mul kB).fun_inv hprod)
  have hlog := (tolman_logRate_hasDerivAt E r hr hactive (1 / (kB * T))).comp T hb
  dsimp only [Function.comp_def] at hlog
  rw [hlog.deriv]
  field_simp [hkB.ne', hT.ne']
  ring

/-- **RT-03.4** Arrhenius law from a temperature-independent activation energy. For a positive
rate constant `k` on `T > 0`, the operational activation energy `R T² d(log k)/dT` equals the
constant `Ea` at every `T > 0` exactly when `k = A exp(-Ea/(R T))` there for some `A > 0`. -/
theorem arrhenius_iff_const_activationEnergy {k : ℝ → ℝ} {Ea R : ℝ} (hR : 0 < R)
    (hk : ∀ T, 0 < T → 0 < k T) :
    (∀ T, 0 < T → HasDerivAt (fun t => Real.log (k t)) (Ea / (R * T ^ 2)) T) ↔
      ∃ A, 0 < A ∧ ∀ T, 0 < T → k T = ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius A Ea R T := by
  have hInv : ∀ T, 0 < T →
      HasDerivAt (fun t => Ea / (R * t)) (-(Ea / (R * T ^ 2))) T := by
    intro T hT
    have hne : R * T ≠ 0 := (mul_pos hR hT).ne'
    have h := (hasDerivAt_const T Ea).fun_div ((hasDerivAt_id' T).const_mul R) hne
    convert h using 1
    field_simp <;> ring
  constructor
  · intro hlog
    set g : ℝ → ℝ := fun t => Real.log (k t) + Ea / (R * t) with hg
    have hgd : ∀ T, 0 < T → HasDerivAt g 0 T := by
      intro T hT
      have h := (hlog T hT).fun_add (hInv T hT)
      simpa only [add_neg_cancel] using h
    have hdiff : DifferentiableOn ℝ g (Set.Ioi 0) := fun T hT =>
      (hgd T hT).differentiableAt.differentiableWithinAt
    have hzero : (Set.Ioi (0 : ℝ)).EqOn (deriv g) 0 := fun T hT => (hgd T hT).deriv
    have hconst : ∀ T, 0 < T → g T = g 1 := fun T hT =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hzero hT
        (Set.mem_Ioi.mpr one_pos)
    refine ⟨Real.exp (g 1), Real.exp_pos _, fun T hT => ?_⟩
    have hT' := hconst T hT
    simp only [hg] at hT'
    rw [ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius, ← Real.exp_log (hk T hT),
      ← Real.exp_add]
    congr 1
    simp only [hg]
    linarith
  · rintro ⟨A, hA, hkA⟩ T hT
    have hev : (fun t => Real.log A - Ea / (R * t)) =ᶠ[nhds T] fun t => Real.log (k t) := by
      filter_upwards [lt_mem_nhds hT] with t ht
      rw [hkA t ht, ChemPaperLib.Kinetics.ArrheniusLaw.log_arrhenius hA]
    have h := ((hasDerivAt_const T (Real.log A)).fun_sub (hInv T hT))
    rw [zero_sub, neg_neg] at h
    exact h.congr_of_eventuallyEq hev.symm

end Coelestis.RateTheory
