import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PP-52 · Quark-model baryon magnetic moments: `μ_p / μ_n = -3/2`

Theory. In the nonrelativistic SU(6) quark model the spin-up proton is the totally symmetric
spin–flavour state of three quarks built from two `u` and one `d`,
`|p↑⟩ = (1/√18) [2 u↑u↑d↓ − u↑u↓d↑ − u↓u↑d↑ + permutations]`. With the magnetic-moment operator
`μ = Σ_q μ_{f_q} σ_z(q)` its expectation value is `μ_p = (4μ_u − μ_d)/3`; the isospin mirror
(u ↔ d) gives `μ_n = (4μ_d − μ_u)/3`. If the quark moments are proportional to the quark charges
(`μ_u = −2 μ_d`) the ratio is `μ_p/μ_n = −3/2`.

Setting and basis convention (fixed). Finite-dimensional, real amplitudes. A configuration of the
three quarks is a function `Fin 3 → QuarkFlavour × QuarkSpin` (quark position ↦ flavour, spin); a
state is a real amplitude on the 64 configurations, `State := Config → ℝ`, with the Euclidean
overlap `overlap ψ φ = Σ_c ψ c * φ c`. The proton `|p↑⟩` is the explicit vector `proton`: the
configuration `protonConfig i j` ("`d` at quark `i`, `↓` at quark `j`, `u` and `↑` elsewhere") has
amplitude `√2/3` when `i = j` and `−1/(3√2)` when `i ≠ j`, and every other configuration has
amplitude `0`. Spin operators act on amplitudes: `spinZ ψ c = (Σ_q s_q / 2) ψ c` with `s = +1`
for `↑` and `−1` for `↓`, and the raising operator `S₊ = Σ_q σ₊(q)` gives
`(spinRaise ψ) c = Σ_{q : c_q has ↑} ψ (c with quark q lowered to ↓)`. The moment operator is
diagonal: `(magneticMoment μu μd ψ) c = (Σ_q μ_{f_q} s_q) ψ c`, with the quark moments `μu`, `μd`
free real parameters. The neutron is the u ↔ d image of the proton, `neutron c = proton (swap c)`
(the isospin rotation, up to an overall sign that does not affect expectation values).

Results.
* `proton_protonConfig`: the explicit amplitudes.
* (a) `permute_proton`: the vector is invariant under every permutation of the three quarks.
* `overlap_proton_self`: normalisation `⟨p↑|p↑⟩ = 1`.
* (b) `spinRaise_proton`, `spinZ_proton`: `S₊|p↑⟩ = 0` and `S_z|p↑⟩ = ½|p↑⟩`, so `|p↑⟩` is a
  highest-weight vector of total spin `1/2`.
* (c) `proton_moment`, `neutron_moment`: `⟨μ⟩_p = (4μ_u − μ_d)/3`, `⟨μ⟩_n = (4μ_d − μ_u)/3`.
* (d) `proton_neutron_ratio`: `μ_u = −2μ_d`, `μ_d ≠ 0` ⇒ `μ_p/μ_n = −3/2`. The hypothesis
  `μ_d ≠ 0` is needed because Lean's division is total (`0/0 = 0`).
* (e) `proton_moment_dirac`, `neutron_moment_dirac`: Dirac quark moments with one common quark
  mass `m`, `μ_u = (2/3) e/(2m)`, `μ_d = (−1/3) e/(2m)`, give `μ_p = e/(2m)` and
  `μ_n = −(2/3) e/(2m)`, i.e. `1` and `−2/3` in units of `e/(2m)`. These are algebraic
  identities valid for every real `e`, `m`; physically `m > 0` is the constituent-quark mass.

Proof sketch. `proton c = Σ_{i,j} [c = protonConfig i j] a_{ij}` with `protonConfig` injective, so
every overlap against `proton` collapses to a nine-term sum over `(i, j)` (`sum_proton_mul`); no
proof enumerates the 64 configurations. A quark permutation `σ` maps `protonConfig i j` to
`protonConfig (σ i) (σ j)` and preserves `a_{ij}`; reindex both sums by `σ`. For `S₊`, lowering
quark `q` of `c` gives `protonConfig i j` exactly when `j = q` and `c` is "`d` at `i`, all spins
up", so `(S₊ p) c = Σ_i [c = allUp i] Σ_q a_{iq} = 0` because `√2/3 − 2/(3√2) = 0`. Each
`protonConfig i j` has one `↓`, so `S_z = 1/2` on the support. The moment of `protonConfig i j`
is `2μ_u − μ_d` (`i = j`) or `μ_d` (`i ≠ j`); with `a² = 2/9`, `1/18` this gives
`3·(2/9)(2μ_u − μ_d) + 6·(1/18) μ_d = (4μ_u − μ_d)/3`. The neutron result reindexes by the
flavour swap.

Not covered: the total-spin operator `S²` itself (spin `1/2` is shown through `S₊ = 0` and
`S_z = 1/2` only); colour (the colour singlet is antisymmetric and factored out); experimental
moments, SU(6) breaking, anomalous moments, relativistic or mass-splitting corrections; the
decuplet and hyperons; any derivation of the quark model from QCD.

Relation to PP-03. PP-03 (`EightfoldWay`) treats SU(3) flavour multiplets on complex `3 × 3`
matrices and tensors; its definitions do not fit this two-flavour spin–flavour vector and are not
imported. This file uses the same quark-model setting at the level of explicit states.

Sources: M. A. B. Bég, B. W. Lee, A. Pais, "SU(6) and Electromagnetic Interactions",
Phys. Rev. Lett. 13, 514 (1964), DOI 10.1103/PhysRevLett.13.514; B. Sakita, "Supermultiplets of
Elementary Particles", Phys. Rev. 136, B1756 (1964), DOI 10.1103/PhysRev.136.B1756.

Catalogue id: PP-?? (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.ParticlePhysics

namespace QuarkModel

/-- The two light quark flavours. -/
inductive QuarkFlavour
  | u
  | d
  deriving DecidableEq, Fintype

/-- The two spin projections along `z`. -/
inductive QuarkSpin
  | up
  | down
  deriving DecidableEq, Fintype

/-- A configuration of three quarks: quark position ↦ (flavour, spin). -/
abbrev Config := Fin 3 → QuarkFlavour × QuarkSpin

/-- A three-quark spin–flavour state: real amplitudes on the configurations. -/
abbrev State := Config → ℝ

/-- The Euclidean overlap `⟨ψ|φ⟩ = Σ_c ψ c φ c` of real amplitude vectors. -/
def overlap (ψ φ : State) : ℝ := ∑ c, ψ c * φ c

/-- `σ_z` eigenvalue: `+1` for `↑`, `−1` for `↓`. -/
def spinSign : QuarkSpin → ℝ
  | .up => 1
  | .down => -1

/-- The quark magnetic moment parameter of a flavour. -/
def flavourMoment (μu μd : ℝ) : QuarkFlavour → ℝ
  | .u => μu
  | .d => μd

/-- The configuration with `d` at quark `i`, spin `↓` at quark `j`, and `u`, `↑` elsewhere. -/
def protonConfig (i j : Fin 3) : Config := fun k =>
  (if k = i then QuarkFlavour.d else QuarkFlavour.u,
    if k = j then QuarkSpin.down else QuarkSpin.up)

/-- The proton amplitude of `protonConfig i j`: `√2/3` if `i = j`, `−1/(3√2)` otherwise. -/
def protonCoeff (i j : Fin 3) : ℝ :=
  if i = j then Real.sqrt 2 / 3 else -1 / (3 * Real.sqrt 2)

/-- The spin-up proton `|p↑⟩` as an explicit amplitude vector: `protonCoeff i j` on
`protonConfig i j` and `0` on every other configuration. -/
def proton (c : Config) : ℝ :=
  ∑ i, ∑ j, if c = protonConfig i j then protonCoeff i j else 0

/-- Exchange of the flavours `u ↔ d`. -/
def swapFlavour : QuarkFlavour → QuarkFlavour
  | .u => .d
  | .d => .u

/-- Exchange `u ↔ d` on every quark, keeping the spins. -/
def swapFlavours (c : Config) : Config := fun q => (swapFlavour (c q).1, (c q).2)

/-- The spin-up neutron: the `u ↔ d` image of the proton. -/
def neutron (c : Config) : ℝ := proton (swapFlavours c)

/-- The action of a permutation `σ` of the three quarks on states. -/
def permute (σ : Equiv.Perm (Fin 3)) (ψ : State) (c : Config) : ℝ := ψ (c ∘ σ)

/-- Lower the spin of quark `q` to `↓`, keeping its flavour. -/
def lowerAt (q : Fin 3) (c : Config) : Config := Function.update c q ((c q).1, QuarkSpin.down)

/-- Total raising operator `S₊ = Σ_q σ₊(q)` on amplitudes: the coefficient of `c` is the sum,
over the quarks `q` with spin `↑` in `c`, of the amplitude of `c` with quark `q` lowered. -/
def spinRaise (ψ : State) (c : Config) : ℝ :=
  ∑ q, if (c q).2 = QuarkSpin.up then ψ (lowerAt q c) else 0

/-- Total `S_z = Σ_q σ_z(q)/2`, diagonal on configurations. -/
def spinZ (ψ : State) (c : Config) : ℝ := (∑ q, spinSign (c q).2) / 2 * ψ c

/-- The eigenvalue of `μ = Σ_q μ_{f_q} σ_z(q)` on a configuration. -/
def momentValue (μu μd : ℝ) (c : Config) : ℝ :=
  ∑ q, flavourMoment μu μd (c q).1 * spinSign (c q).2

/-- The magnetic-moment operator `μ = Σ_q μ_{f_q} σ_z(q)`, diagonal on configurations. -/
def magneticMoment (μu μd : ℝ) (ψ : State) (c : Config) : ℝ := momentValue μu μd c * ψ c

/-! ## Elementary facts about the explicit vector -/

private theorem protonConfig_injective {i j i' j' : Fin 3}
    (hEq : protonConfig i j = protonConfig i' j') : i = i' ∧ j = j' := by
  constructor
  · by_contra hne
    have hFl := congrArg (fun c : Config => (c i).1) hEq
    simp [protonConfig, hne] at hFl
  · by_contra hne
    have hSp := congrArg (fun c : Config => (c j).2) hEq
    simp [protonConfig, hne] at hSp

/-- The explicit amplitudes of the proton vector. -/
theorem proton_protonConfig (i j : Fin 3) : proton (protonConfig i j) = protonCoeff i j := by
  unfold proton
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    exact if_neg fun hEq => hj' (protonConfig_injective hEq).2.symm
  · intro hj
    exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ =>
      if_neg fun hEq => hi' (protonConfig_injective hEq).1.symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Pairing against the proton collapses to a nine-term sum over `(i, j)`. -/
private theorem sum_proton_mul (g : Config → ℝ) :
    ∑ c, proton c * g c = ∑ i, ∑ j, protonCoeff i j * g (protonConfig i j) := by
  simp only [proton, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ite_mul]

private theorem inv_three_sqrt_two : 1 / (3 * Real.sqrt 2) = Real.sqrt 2 / 6 := by
  have hSq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination -3 * hSq

private theorem protonCoeff_eq (i j : Fin 3) :
    protonCoeff i j = if i = j then Real.sqrt 2 / 3 else -(Real.sqrt 2 / 6) := by
  unfold protonCoeff
  rw [neg_div, inv_three_sqrt_two]

private theorem protonCoeff_sq (i j : Fin 3) :
    protonCoeff i j ^ 2 = if i = j then 2 / 9 else 1 / 18 := by
  rw [protonCoeff_eq]
  split_ifs
  · rw [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  · rw [neg_sq, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num

private theorem sum_ite_self (i : Fin 3) (x y : ℝ) :
    ∑ q : Fin 3, (if i = q then x else y) = x + 2 * y := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

private theorem sum_diag_offdiag (x y : ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, (if i = j then x else y) = 3 * x + 6 * y := by
  rw [Finset.sum_congr rfl fun i _ => sum_ite_self i x y, Fin.sum_univ_three]
  ring

/-- Each row of the coefficient matrix sums to zero: `√2/3 − 2/(3√2) = 0`. -/
private theorem protonCoeff_sum_right (i : Fin 3) : ∑ q, protonCoeff i q = 0 := by
  simp only [protonCoeff_eq]
  rw [sum_ite_self]
  ring

/-! ## (a) Permutation symmetry -/

private theorem protonConfig_comp_perm (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    protonConfig (σ i) (σ j) ∘ σ = protonConfig i j := by
  funext k
  simp [protonConfig]

private theorem comp_perm_eq_protonConfig_iff (σ : Equiv.Perm (Fin 3)) (c : Config)
    (i j : Fin 3) : c ∘ σ = protonConfig i j ↔ c = protonConfig (σ i) (σ j) := by
  constructor
  · intro hEq
    apply (Equiv.surjective σ).injective_comp_right
    show c ∘ σ = protonConfig (σ i) (σ j) ∘ σ
    rw [hEq, protonConfig_comp_perm]
  · rintro rfl
    exact protonConfig_comp_perm σ i j

private theorem protonCoeff_perm (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    protonCoeff (σ i) (σ j) = protonCoeff i j := by
  simp [protonCoeff]

/-- (a) The proton vector is invariant under every permutation of the three quarks. -/
theorem permute_proton (σ : Equiv.Perm (Fin 3)) : permute σ proton = proton := by
  funext c
  unfold permute proton
  calc (∑ i, ∑ j, if c ∘ σ = protonConfig i j then protonCoeff i j else 0)
      = ∑ i, ∑ j,
          if c = protonConfig (σ i) (σ j) then protonCoeff (σ i) (σ j) else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [protonCoeff_perm]
        exact if_congr (comp_perm_eq_protonConfig_iff σ c i j) rfl rfl
    _ = ∑ i, ∑ j, if c = protonConfig i j then protonCoeff i j else 0 := by
        refine Fintype.sum_equiv σ _ _ fun i => ?_
        exact Fintype.sum_equiv σ _ _ fun j => rfl

/-! ## Normalisation -/

/-- The proton vector is normalised: `3·(2/9) + 6·(1/18) = 1`. -/
theorem overlap_proton_self : overlap proton proton = 1 := by
  unfold overlap
  rw [sum_proton_mul]
  simp only [proton_protonConfig, ← sq, protonCoeff_sq]
  rw [sum_diag_offdiag]
  norm_num

/-! ## (b) Spin: `S₊ |p↑⟩ = 0` and `S_z |p↑⟩ = ½ |p↑⟩` -/

/-- The configuration with `d` at quark `i`, `u` elsewhere, and all spins `↑`. -/
private def allUpConfig (i : Fin 3) : Config := fun k =>
  (if k = i then QuarkFlavour.d else QuarkFlavour.u, QuarkSpin.up)

private theorem lowerAt_ne_protonConfig (c : Config) (i : Fin 3) {q j : Fin 3} (hqj : q ≠ j) :
    lowerAt q c ≠ protonConfig i j := by
  intro hEq
  have hSpin := congrArg (fun c' : Config => (c' q).2) hEq
  simp [lowerAt, protonConfig, hqj] at hSpin

private theorem lowerAt_eq_protonConfig_iff {c : Config} {q : Fin 3}
    (hUp : (c q).2 = QuarkSpin.up) (i : Fin 3) :
    lowerAt q c = protonConfig i q ↔ c = allUpConfig i := by
  constructor
  · intro hEq
    funext k
    by_cases hkq : k = q
    · rw [hkq]
      have hFst : (c q).1 = (protonConfig i q q).1 := by
        simpa [lowerAt] using congrArg (fun c' : Config => (c' q).1) hEq
      exact Prod.ext hFst hUp
    · have hk : c k = protonConfig i q k := by
        simpa [lowerAt, hkq] using congrFun hEq k
      rw [hk]
      simp [protonConfig, allUpConfig, hkq]
  · rintro rfl
    funext k
    by_cases hkq : k = q
    · rw [hkq]
      simp [lowerAt, protonConfig, allUpConfig]
    · simp [lowerAt, protonConfig, allUpConfig, hkq]

private theorem raise_term (c : Config) (q : Fin 3) :
    (if (c q).2 = QuarkSpin.up then proton (lowerAt q c) else 0) =
      ∑ i, if c = allUpConfig i then protonCoeff i q else 0 := by
  by_cases hUp : (c q).2 = QuarkSpin.up
  · rw [if_pos hUp]
    unfold proton
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single q]
    · exact if_congr (lowerAt_eq_protonConfig_iff hUp i) rfl rfl
    · intro j _ hjq
      exact if_neg (lowerAt_ne_protonConfig c i (Ne.symm hjq))
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  · rw [if_neg hUp]
    symm
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    rintro rfl
    exact hUp rfl

/-- (b) The total raising operator annihilates the proton vector. -/
theorem spinRaise_proton : spinRaise proton = 0 := by
  funext c
  rw [Pi.zero_apply]
  unfold spinRaise
  simp only [raise_term]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hc : c = allUpConfig i
  · simp only [if_pos hc]
    exact protonCoeff_sum_right i
  · simp only [if_neg hc, Finset.sum_const_zero]

private theorem spinTotal_protonConfig (i j : Fin 3) :
    ∑ q, spinSign (protonConfig i j q).2 = 1 := by
  fin_cases j <;> simp [protonConfig, spinSign, Fin.sum_univ_three] <;> norm_num

/-- (b) The proton vector has `S_z = +1/2`. -/
theorem spinZ_proton : spinZ proton = (1 / 2 : ℝ) • proton := by
  funext c
  rw [Pi.smul_apply, smul_eq_mul]
  unfold spinZ proton
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hc : c = protonConfig i j
  · simp only [if_pos hc]
    subst hc
    rw [spinTotal_protonConfig]
  · simp only [if_neg hc, mul_zero]

/-! ## (c) Magnetic moments -/

private theorem momentValue_protonConfig (μu μd : ℝ) (i j : Fin 3) :
    momentValue μu μd (protonConfig i j) = if i = j then 2 * μu - μd else μd := by
  fin_cases i <;> fin_cases j <;>
    simp [momentValue, protonConfig, flavourMoment, spinSign, Fin.sum_univ_three] <;> ring

/-- (c) The quark-model proton moment `⟨p↑|μ|p↑⟩ = (4μ_u − μ_d)/3`. -/
theorem proton_moment (μu μd : ℝ) :
    overlap proton (magneticMoment μu μd proton) = (4 * μu - μd) / 3 := by
  unfold overlap magneticMoment
  rw [sum_proton_mul]
  have hTerm : ∀ i j : Fin 3,
      protonCoeff i j * (momentValue μu μd (protonConfig i j) * proton (protonConfig i j)) =
        if i = j then 2 / 9 * (2 * μu - μd) else 1 / 18 * μd := by
    intro i j
    rw [proton_protonConfig, show ∀ a m : ℝ, a * (m * a) = a ^ 2 * m from fun a m => by ring,
      protonCoeff_sq, momentValue_protonConfig]
    split_ifs <;> rfl
  simp only [hTerm]
  rw [sum_diag_offdiag]
  ring

private theorem swapFlavour_swapFlavour (f : QuarkFlavour) : swapFlavour (swapFlavour f) = f := by
  cases f <;> rfl

private theorem swapFlavours_swapFlavours (c : Config) : swapFlavours (swapFlavours c) = c := by
  funext q
  simp [swapFlavours, swapFlavour_swapFlavour]

/-- The flavour swap as an involutive bijection of configurations. -/
private def flavourSwapEquiv : Config ≃ Config :=
  ⟨swapFlavours, swapFlavours, swapFlavours_swapFlavours, swapFlavours_swapFlavours⟩

private theorem flavourMoment_swap (μu μd : ℝ) (f : QuarkFlavour) :
    flavourMoment μd μu (swapFlavour f) = flavourMoment μu μd f := by
  cases f <;> rfl

private theorem momentValue_swapFlavours (μu μd : ℝ) (c : Config) :
    momentValue μd μu (swapFlavours c) = momentValue μu μd c := by
  simp [momentValue, swapFlavours, flavourMoment_swap]

/-- (c) The isospin mirror: `⟨n↑|μ|n↑⟩ = (4μ_d − μ_u)/3`. -/
theorem neutron_moment (μu μd : ℝ) :
    overlap neutron (magneticMoment μu μd neutron) = (4 * μd - μu) / 3 := by
  rw [← proton_moment μd μu]
  unfold overlap magneticMoment neutron
  refine Fintype.sum_equiv flavourSwapEquiv _ _ fun c => ?_
  show proton (swapFlavours c) * (momentValue μu μd c * proton (swapFlavours c)) =
    proton (swapFlavours c) * (momentValue μd μu (swapFlavours c) * proton (swapFlavours c))
  rw [momentValue_swapFlavours]

/-! ## (d) The SU(6) ratio and (e) Dirac moments -/

/-- (d) If the quark moments are in the ratio of the quark charges, `μ_u = −2 μ_d` with
`μ_d ≠ 0`, then `μ_p / μ_n = −3/2`. -/
theorem proton_neutron_ratio (μu μd : ℝ) (hRatio : μu = -2 * μd) (hNonzero : μd ≠ 0) :
    overlap proton (magneticMoment μu μd proton) /
      overlap neutron (magneticMoment μu μd neutron) = -3 / 2 := by
  rw [proton_moment, neutron_moment, hRatio]
  have hDen : (4 * μd - -2 * μd) / 3 ≠ 0 := by
    intro hZero
    apply hNonzero
    linarith
  rw [show (4 * (-2 * μd) - μd) / 3 = -3 / 2 * ((4 * μd - -2 * μd) / 3) by ring]
  exact mul_div_cancel_right₀ _ hDen

/-- (e) Dirac quark moments `μ_q = e_q/(2m)` with a common quark mass `m`: `μ_p = e/(2m)`. -/
theorem proton_moment_dirac (e m : ℝ) :
    overlap proton (magneticMoment (2 / 3 * (e / (2 * m))) (-1 / 3 * (e / (2 * m))) proton) =
      e / (2 * m) := by
  rw [proton_moment]
  ring

/-- (e) Dirac quark moments `μ_q = e_q/(2m)` with a common quark mass `m`:
`μ_n = −(2/3) e/(2m)`. -/
theorem neutron_moment_dirac (e m : ℝ) :
    overlap neutron (magneticMoment (2 / 3 * (e / (2 * m))) (-1 / 3 * (e / (2 * m))) neutron) =
      -2 / 3 * (e / (2 * m)) := by
  rw [neutron_moment]
  ring

end QuarkModel

end Coelestis.ParticlePhysics
