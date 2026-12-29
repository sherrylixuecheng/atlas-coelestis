import CoelestisShared.Physlib.QuantumMechanics
import Coelestis.NuclearPhysics.SchmidtLines

/-!
# AM-01 · Landé g-factor from the projection theorem

**Theory.** In an `LS`-coupled atomic level the orbital and spin angular momenta `L` and `S` add
to `J = L + S`, and the magnetic moment is `μ = −(μ_B/ħ)(g_L L + g_S S)` with `g_L = 1`,
`g_S = 2`. Within one multiplet of fixed `J`, `L` and `S` the projection theorem (a consequence of
Wigner–Eckart, SY-05) says that the compression of the vector operator `μ` is a multiple of `J`:
`⟨J m'|μ|J m⟩ = (⟨μ·J⟩/J(J+1)) ⟨J m'|J|J m⟩`. Because `[L_i, S_j] = 0`,
`L·J = (J² + L² − S²)/2` and `S·J = (J² + S² − L²)/2`, so on the multiplet `μ·J` is the scalar
`[g_L(J(J+1) − S(S+1) + L(L+1)) + g_S(J(J+1) + S(S+1) − L(L+1))]/2` and the constant is the
Landé factor
`g_J = g_L [J(J+1) − S(S+1) + L(L+1)]/(2J(J+1)) + g_S [J(J+1) + S(S+1) − L(L+1)]/(2J(J+1))`,
which for `g_L = 1`, `g_S = 2` is `g_J = 1 + [J(J+1) + S(S+1) − L(L+1)]/(2J(J+1))`.

**Setting.** Catalogue setting finite-dim; the algebra itself needs no dimension hypothesis.
`L` is an angular momentum on a complex vector space `V` and `S` one on `W`, both Physlib
`AngularMomentumRepresentation`s (three operators with `[J_x, J_y] = i J_z` and cyclic). They act
on `V ⊗ W` as `L_i ⊗ 1` and `1 ⊗ S_i`, so `[L_i, S_j] = 0` holds by construction, and the total
angular momentum is Physlib's `tensor`, `J_i = L_i ⊗ 1 + 1 ⊗ S_i`. Units `ħ = 1`.
* `orbital_dot_total`, `spin_dot_total`, `magMoment_dot_total`: the operator identities for
  `L·J`, `S·J` and `μ·J` on all of `V ⊗ W` (no hypotheses).
* `lande_g_of_projection`: the multiplet is a submodule `M ≠ ⊥`, invariant under each `J_i`, on
  which `J²`, `L²`, `S²` act as the scalars `J(J+1)`, `L(L+1)`, `S(S+1)` (real `J, L, S`) with
  `J(J+1) ≠ 0`. The projection theorem is an explicit hypothesis `hProj`: for a linear map `π`
  that is the identity on `M` (the projector onto the multiplet, or any other such map),
  `π μ_i ψ = g J_i ψ` for every `ψ ∈ M` and `i`. Conclusion: `g = g_J`.
* `zeeman_of_projection`: then `π μ_z ψ = g_J m ψ` for `ψ ∈ M` with `J_z ψ = m ψ`.
* `landeGFactor_electron` and the values `S = 0 ⇒ g_J = 1`, `L = 0 ⇒ g_J = 2`,
  `²P_{1/2}: 2/3`, `²P_{3/2}: 4/3`.
* `landeG_eq_landeGFactor`: NP-08's spin-½ `landeG` is `landeGFactor` at `S = 1/2`.
* `vectorDotJ_sl2Operator`, `projection_theorem_scalar`: on Physlib's spin-`j` multiplet
  `V(2j)`, every vector operator is `T = c • J` (Physlib's operator-level projection theorem) and
  the scalar is `c = ⟨T·J⟩/(j(j+1))`: `T·J = c j(j+1)`.

**Projection theorem joined (appended block).** `lande_g_multiplet` and `zeeman_multiplet`
derive the projection theorem on the multiplet (`projection_theorem_multiplet`, for any vector
operator, via `[J², T] = 2i T × J + 2T`) and so drop `hProj`; `μ` is shown to be a vector
operator (`isVectorOp_magMoment`). The projector `π` onto `M` is assumed to commute with `J²`.

**Not covered here.** Quantization of
`J, L, S` (they are arbitrary reals subject to the hypotheses), the existence of such a multiplet,
the anomalous moment `g_S ≈ 2.0023`, `jj` coupling, hyperfine structure, and the Paschen–Back
regime where the field mixes multiplets.

**Proof sketch.**
* `L·J = L² + L·S` and Physlib's `Jsq_tensor` (`J² = L² + S² + 2 L·S`) give the operator
  identities; they are checked on pure tensors (`TensorProduct.ext'`) and closed by `module`.
* For a nonzero `ψ ∈ M`, compute `π (μ·J ψ)` twice: by `hProj` and `J`-invariance of `M` it is
  `g Σ_i J_i J_i ψ = g J(J+1) ψ`; by `magMoment_dot_total` and the scalar actions it is
  `[g_L(…) + g_S(…)]/2 · ψ`. Cancelling `ψ` and dividing by `2J(J+1)` gives `g = g_J`.
* The numerical values are `field_simp`/`norm_num`; agreement with NP-08 is `ring`.
* `projection_theorem_scalar`: Physlib gives `T = c • sl2Operator n`; `vectorDotJ` is linear in `T`
  and `vectorDotJ (sl2Operator n) = J²` using `E F = F E + H`; then Physlib's `Jsq_standard`.

Catalogue id: AM-01.
-/

namespace Coelestis.AMOPhysics

open scoped TensorProduct
open PhyslibAlpha.Sl2 PhyslibAlpha.Sl2.AngularMomentumRepresentation

noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The three Cartesian components `(J_x, J_y, J_z)` of an angular momentum, indexed by `Fin 3`. -/
def angComp (ρ : AngularMomentumRepresentation V) : Fin 3 → Module.End ℂ V :=
  ![ρ.Jx, ρ.Jy, ρ.Jz]

/-- The orbital angular momentum `L_i ⊗ 1` acting on the coupled space `V ⊗ W`. -/
def orbitalOp (ρL : AngularMomentumRepresentation V) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (i : Fin 3) : Module.End ℂ (V ⊗[ℂ] W) :=
  (angComp ρL i).rTensor W

/-- The spin angular momentum `1 ⊗ S_i` acting on the coupled space `V ⊗ W`. -/
def spinOp (V : Type*) [AddCommGroup V] [Module ℂ V] (ρS : AngularMomentumRepresentation W)
    (i : Fin 3) : Module.End ℂ (V ⊗[ℂ] W) :=
  (angComp ρS i).lTensor V

/-- The total angular momentum `J_i = L_i ⊗ 1 + 1 ⊗ S_i` (Physlib's `tensor`). -/
def totalOp (ρL : AngularMomentumRepresentation V) (ρS : AngularMomentumRepresentation W)
    (i : Fin 3) : Module.End ℂ (V ⊗[ℂ] W) :=
  angComp (tensor ρL ρS) i

/-- The magnetic-moment operator `μ_i = g_L L_i + g_S S_i`; the physical moment is
`−(μ_B/ħ) μ`. -/
def magMoment (gL gS : ℝ) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) (i : Fin 3) : Module.End ℂ (V ⊗[ℂ] W) :=
  (gL : ℂ) • orbitalOp ρL W i + (gS : ℂ) • spinOp V ρS i

/-- The scalar product `A · J = Σ_i A_i J_i` of a vector of operators with the total angular
momentum. -/
def dotTotal (A : Fin 3 → Module.End ℂ (V ⊗[ℂ] W)) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) : Module.End ℂ (V ⊗[ℂ] W) :=
  ∑ i, A i * totalOp ρL ρS i

/-- **`L · J = (J² + L² − S²)/2`** as an operator identity on `V ⊗ W`. -/
theorem orbital_dot_total (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) :
    (2 : ℂ) • dotTotal (orbitalOp ρL W) ρL ρS =
      (tensor ρL ρS).Jsq + ρL.Jsq.rTensor W - ρS.Jsq.lTensor V := by
  rw [Jsq_tensor]
  refine TensorProduct.ext' fun x y => ?_
  simp only [dotTotal, orbitalOp, totalOp, angComp, tensor, Fin.sum_univ_three, Jsq, dot,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, diagEnd_tmul, map_add, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, TensorProduct.map_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_add]
  module

/-- **`S · J = (J² + S² − L²)/2`** as an operator identity on `V ⊗ W`. -/
theorem spin_dot_total (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) :
    (2 : ℂ) • dotTotal (spinOp V ρS) ρL ρS =
      (tensor ρL ρS).Jsq + ρS.Jsq.lTensor V - ρL.Jsq.rTensor W := by
  rw [Jsq_tensor]
  refine TensorProduct.ext' fun x y => ?_
  simp only [dotTotal, spinOp, totalOp, angComp, tensor, Fin.sum_univ_three, Jsq, dot,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, diagEnd_tmul, map_add, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, TensorProduct.map_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_add]
  module


/-- **`μ · J`** for `μ = g_L L + g_S S`:
`2 μ · J = g_L (J² + L² − S²) + g_S (J² + S² − L²)`. -/
theorem magMoment_dot_total (gL gS : ℝ) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) :
    (2 : ℂ) • dotTotal (magMoment gL gS ρL ρS) ρL ρS =
      (gL : ℂ) • ((tensor ρL ρS).Jsq + ρL.Jsq.rTensor W - ρS.Jsq.lTensor V) +
        (gS : ℂ) • ((tensor ρL ρS).Jsq + ρS.Jsq.lTensor V - ρL.Jsq.rTensor W) := by
  have hlin : dotTotal (magMoment gL gS ρL ρS) ρL ρS =
      (gL : ℂ) • dotTotal (orbitalOp ρL W) ρL ρS + (gS : ℂ) • dotTotal (spinOp V ρS) ρL ρS := by
    simp only [dotTotal, magMoment, add_mul, smul_mul_assoc, Finset.sum_add_distrib,
      Finset.smul_sum]
  rw [← orbital_dot_total, ← spin_dot_total, hlin, smul_add, smul_comm (2 : ℂ) (gL : ℂ),
    smul_comm (2 : ℂ) (gS : ℂ)]

/-- The Landé factor
`g_J = g_L [J(J+1) − S(S+1) + L(L+1)]/(2J(J+1)) + g_S [J(J+1) + S(S+1) − L(L+1)]/(2J(J+1))`,
with arguments `g_L g_S J L S`. (Lean's division by zero gives `0` when `J(J+1) = 0`.) -/
def landeGFactor (gL gS j l s : ℝ) : ℝ :=
  (gL * (j * (j + 1) - s * (s + 1) + l * (l + 1)) +
      gS * (j * (j + 1) + s * (s + 1) - l * (l + 1))) / (2 * j * (j + 1))

/-- **Landé `g`-factor from the projection theorem.** Let `M` be a nonzero multiplet of the coupled
space, invariant under `J`, on which `J²`, `L²`, `S²` act as `J(J+1)`, `L(L+1)`, `S(S+1)` with
`J(J+1) ≠ 0`. Let `π` be any linear map that is the identity on `M` (for instance the projector
onto `M`). If the compression of `μ = g_L L + g_S S` to `M` is a multiple of `J`,
`π μ_i ψ = g J_i ψ` for `ψ ∈ M` (the projection theorem, taken as hypothesis `hProj`), then the
constant is the Landé factor, `g = g_J`. -/
theorem lande_g_of_projection (gL gS j l s : ℝ) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) (M : Submodule ℂ (V ⊗[ℂ] W))
    (hJsq : ∀ ψ ∈ M, (tensor ρL ρS).Jsq ψ = ((j * (j + 1) : ℝ) : ℂ) • ψ)
    (hLsq : ∀ ψ ∈ M, ρL.Jsq.rTensor W ψ = ((l * (l + 1) : ℝ) : ℂ) • ψ)
    (hSsq : ∀ ψ ∈ M, ρS.Jsq.lTensor V ψ = ((s * (s + 1) : ℝ) : ℂ) • ψ)
    (hInv : ∀ i, ∀ ψ ∈ M, totalOp ρL ρS i ψ ∈ M) (hNe : M ≠ ⊥) (hj : j * (j + 1) ≠ 0)
    (π : Module.End ℂ (V ⊗[ℂ] W)) (hπ : ∀ ψ ∈ M, π ψ = ψ) (g : ℂ)
    (hProj : ∀ i, ∀ ψ ∈ M, π (magMoment gL gS ρL ρS i ψ) = g • totalOp ρL ρS i ψ) :
    g = (landeGFactor gL gS j l s : ℂ) := by
  obtain ⟨ψ, hψM, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNe
  have hsq : (tensor ρL ρS).Jsq ψ = ∑ i, totalOp ρL ρS i (totalOp ρL ρS i ψ) := by
    simp [Jsq, totalOp, angComp, Fin.sum_univ_three, add_assoc]
  have h1 : π (dotTotal (magMoment gL gS ρL ρS) ρL ρS ψ) =
      (g * ((j * (j + 1) : ℝ) : ℂ)) • ψ := by
    rw [dotTotal, LinearMap.sum_apply, map_sum]
    simp only [mul_apply_eq_comp]
    rw [Finset.sum_congr rfl fun i _ => hProj i _ (hInv i ψ hψM), ← Finset.smul_sum, ← hsq,
      hJsq ψ hψM, smul_smul]
  have h2 := congrArg (fun A : Module.End ℂ (V ⊗[ℂ] W) => π (A ψ))
    (magMoment_dot_total gL gS ρL ρS)
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, map_smul, h1,
    hJsq ψ hψM, hLsq ψ hψM, hSsq ψ hψM, hπ ψ hψM, smul_smul, ← sub_smul,
    ← add_smul] at h2
  have h3 := smul_left_injective ℂ hψ0 h2
  rw [landeGFactor]
  have hj' : ((j * (j + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hj
  push_cast at h3 hj' ⊢
  rw [eq_div_iff (by rw [mul_assoc]; exact mul_ne_zero two_ne_zero hj')]
  linear_combination h3

/-- **Zeeman matrix elements.** Under the hypotheses of `lande_g_of_projection`, a state `ψ ∈ M`
with `J_z ψ = m ψ` satisfies `π μ_z ψ = g_J m ψ`, i.e. `⟨J m|μ_z|J m⟩ = g_J m`. -/
theorem zeeman_of_projection (gL gS j l s : ℝ) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) (M : Submodule ℂ (V ⊗[ℂ] W))
    (hJsq : ∀ ψ ∈ M, (tensor ρL ρS).Jsq ψ = ((j * (j + 1) : ℝ) : ℂ) • ψ)
    (hLsq : ∀ ψ ∈ M, ρL.Jsq.rTensor W ψ = ((l * (l + 1) : ℝ) : ℂ) • ψ)
    (hSsq : ∀ ψ ∈ M, ρS.Jsq.lTensor V ψ = ((s * (s + 1) : ℝ) : ℂ) • ψ)
    (hInv : ∀ i, ∀ ψ ∈ M, totalOp ρL ρS i ψ ∈ M) (hj : j * (j + 1) ≠ 0)
    (π : Module.End ℂ (V ⊗[ℂ] W)) (hπ : ∀ ψ ∈ M, π ψ = ψ) (g : ℂ)
    (hProj : ∀ i, ∀ ψ ∈ M, π (magMoment gL gS ρL ρS i ψ) = g • totalOp ρL ρS i ψ)
    (m : ℝ) (ψ : V ⊗[ℂ] W) (hψM : ψ ∈ M) (hm : (tensor ρL ρS).Jz ψ = (m : ℂ) • ψ) :
    π (magMoment gL gS ρL ρS 2 ψ) = ((landeGFactor gL gS j l s * m : ℝ) : ℂ) • ψ := by
  by_cases hψ0 : ψ = 0
  · simp [hψ0]
  have hNe : M ≠ ⊥ := fun h => hψ0 (by simpa [h] using hψM)
  rw [hProj 2 ψ hψM, lande_g_of_projection gL gS j l s ρL ρS M hJsq hLsq hSsq hInv hNe hj π hπ g
    hProj]
  simp only [totalOp, angComp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [hm, smul_smul]
  push_cast
  rfl

/-- With `g_L = 1`, `g_S = 2`:
`g_J = 1 + [J(J+1) + S(S+1) − L(L+1)]/(2J(J+1))`. -/
theorem landeGFactor_electron (j l s : ℝ) (hj : j * (j + 1) ≠ 0) :
    landeGFactor 1 2 j l s =
      1 + (j * (j + 1) + s * (s + 1) - l * (l + 1)) / (2 * j * (j + 1)) := by
  have hj2 : 2 * j * (j + 1) ≠ 0 := by
    rw [mul_assoc]; exact mul_ne_zero two_ne_zero hj
  rw [landeGFactor, one_add_div hj2]
  congr 1
  ring

/-- `S = 0` (so `J = L`): `g_J = 1`. -/
theorem landeGFactor_spinless (j : ℝ) (hj : j * (j + 1) ≠ 0) : landeGFactor 1 2 j j 0 = 1 := by
  rw [landeGFactor_electron j j 0 hj]
  have hj2 : 2 * j * (j + 1) ≠ 0 := by
    rw [mul_assoc]; exact mul_ne_zero two_ne_zero hj
  field_simp
  ring

/-- `L = 0` (so `J = S`): `g_J = 2`. -/
theorem landeGFactor_orbitless (j : ℝ) (hj : j * (j + 1) ≠ 0) : landeGFactor 1 2 j 0 j = 2 := by
  rw [landeGFactor_electron j 0 j hj]
  have hj2 : 2 * j * (j + 1) ≠ 0 := by
    rw [mul_assoc]; exact mul_ne_zero two_ne_zero hj
  rw [show j * (j + 1) + j * (j + 1) - 0 * (0 + 1) = 2 * j * (j + 1) by ring, div_self hj2]
  norm_num

/-- `²P_{1/2}` (`L = 1`, `S = 1/2`, `J = 1/2`): `g_J = 2/3`. -/
theorem landeGFactor_2P_half : landeGFactor 1 2 (1 / 2) 1 (1 / 2) = 2 / 3 := by
  norm_num [landeGFactor]

/-- `²P_{3/2}` (`L = 1`, `S = 1/2`, `J = 3/2`): `g_J = 4/3`. -/
theorem landeGFactor_2P_three_halves : landeGFactor 1 2 (3 / 2) 1 (1 / 2) = 4 / 3 := by
  norm_num [landeGFactor]

/-- **Agreement with NP-08.** The spin-½ Landé factor `landeG g_l g_s l j` of
`Coelestis.NuclearPhysics` (Schmidt lines) is `landeGFactor` at `S = 1/2`. -/
theorem landeG_eq_landeGFactor (gl gs l j : ℝ) :
    Coelestis.NuclearPhysics.landeG gl gs l j = landeGFactor gl gs j l (1 / 2) := by
  unfold Coelestis.NuclearPhysics.landeG landeGFactor
  congr 1
  ring

open StandardSl2Module in
/-- For an operator-valued map `T` on `V(n)` written in Physlib's spherical basis
(`T v₀ = T₊`, `T v₁ = −2 T_z`, `T v₂ = −2 T₋`, the convention of `sl2Operator`), the scalar
product `T · J = (T₊ J₋ + T₋ J₊)/2 + T_z J_z`. -/
def vectorDotJ {n : ℕ}
    (T : StandardSl2Module ℂ 2 →ₗ[ℂ] StandardSl2Module ℂ n →ₗ[ℂ] StandardSl2Module ℂ n) :
    Module.End ℂ (StandardSl2Module ℂ n) :=
  (1 / 2 : ℂ) • (T (vNat 2 0) * ρF) - (1 / 4 : ℂ) • (T (vNat 2 1) * ρH) -
    (1 / 4 : ℂ) • (T (vNat 2 2) * ρE)

/-- The normalisation check: `J · J = J²` for `T = sl2Operator n`, the angular momentum itself. -/
theorem vectorDotJ_sl2Operator (n : ℕ) :
    vectorDotJ (sl2Operator (K := ℂ) n) = (standard n).Jsq := by
  rw [vectorDotJ, sl2Operator_vNat_zero, sl2Operator_vNat_one, sl2Operator_vNat_two, Jsq,
    Jsq_eq_Jp_mul_Jm, standard_Jp, standard_Jm, standard_Jz]
  have h := ρE_mul_ρF' (K := ℂ) (n := n)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, h]
  module

/-- **Projection theorem with its scalar.** Every vector operator `T` on the spin-`j` multiplet
`V(2j)` (`n = 2j`) is `c • J` (Physlib's `IsTensorOperator.exists_eq_smul_sl2Operator`), and
`T · J = c j(j+1)`, i.e. `c = ⟨T · J⟩/(j(j+1))`. -/
theorem projection_theorem_scalar {n : ℕ}
    {T : StandardSl2Module ℂ 2 →ₗ[ℂ] StandardSl2Module ℂ n →ₗ[ℂ] StandardSl2Module ℂ n}
    (hT : IsTensorOperator T) :
    ∃ c : ℂ, T = c • sl2Operator n ∧
      vectorDotJ T = (c * ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1))) • 1 := by
  obtain ⟨c, rfl⟩ := hT.exists_eq_smul_sl2Operator
  refine ⟨c, rfl, ?_⟩
  have hlin : vectorDotJ (c • sl2Operator (K := ℂ) n) =
      c • vectorDotJ (sl2Operator (K := ℂ) n) := by
    simp only [vectorDotJ, LinearMap.smul_apply, smul_mul_assoc, smul_sub, smul_comm c]
  rw [hlin, vectorDotJ_sl2Operator, Jsq_standard, smul_smul]

-- ==== appended: R-AM01-CD02-CD03 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ### The projection theorem on the multiplet (discharges `hProj`)

`lande_g_multiplet` proves the conclusion of `lande_g_of_projection` without the hypothesis
`hProj`: the projection theorem is derived on the multiplet itself from the vector-operator
commutators `[J_a, μ_b] = i ε_{abc} μ_c`, by the commutator route (`[J², T] = 2i T × J + 2T`,
compressed twice with a projector that commutes with `J²`), not through Physlib's `V(2J)`.
No irreducibility of the multiplet is used. -/

/-- **Vector operator.** The triple `T` is a vector operator with respect to the angular
momentum `J`: `[J_a, T_b] = i ε_{abc} T_c`, written with indices mod 3 as `[J_a, T_a] = 0`,
`[J_a, T_{a+1}] = i T_{a+2}` and `[J_{a+1}, T_a] = −i T_{a+2}`. -/
def IsVectorOp {X : Type*} [AddCommGroup X] [Module ℂ X] (J T : Fin 3 → Module.End ℂ X) :
    Prop :=
  (∀ a, J a * T a - T a * J a = 0) ∧
    (∀ a, J a * T (a + 1) - T (a + 1) * J a = Complex.I • T (a + 2)) ∧
    (∀ a, J (a + 1) * T a - T a * J (a + 1) = -(Complex.I • T (a + 2)))

private lemma apply_of_comm {X : Type*} [AddCommGroup X] [Module ℂ X]
    {A B C : Module.End ℂ X} (h : A * B - B * A = C) (v : X) : A (B v) = B (A v) + C v := by
  rw [← h, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  abel

private lemma I_smul_I_smul {X : Type*} [AddCommGroup X] [Module ℂ X] (w : X) :
    Complex.I • Complex.I • w = -w := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private lemma isVectorOp_angComp {X : Type*} [AddCommGroup X] [Module ℂ X]
    (ρ : AngularMomentumRepresentation X) : IsVectorOp (angComp ρ) (angComp ρ) := by
  have hxy : ρ.Jx * ρ.Jy - ρ.Jy * ρ.Jx = Complex.I • ρ.Jz := ρ.comm_xy
  have hyz : ρ.Jy * ρ.Jz - ρ.Jz * ρ.Jy = Complex.I • ρ.Jx := ρ.comm_yz
  have hzx : ρ.Jz * ρ.Jx - ρ.Jx * ρ.Jz = Complex.I • ρ.Jy := ρ.comm_zx
  refine ⟨fun a => sub_self _, fun a => ?_, fun a => ?_⟩
  · fin_cases a
    · exact hxy
    · exact hyz
    · exact hzx
  · fin_cases a
    · show ρ.Jy * ρ.Jx - ρ.Jx * ρ.Jy = -(Complex.I • ρ.Jz)
      rw [← hxy]; abel
    · show ρ.Jz * ρ.Jy - ρ.Jy * ρ.Jz = -(Complex.I • ρ.Jx)
      rw [← hyz]; abel
    · show ρ.Jx * ρ.Jz - ρ.Jz * ρ.Jx = -(Complex.I • ρ.Jy)
      rw [← hzx]; abel

private lemma isVectorOp_add_smul {X : Type*} [AddCommGroup X] [Module ℂ X]
    {J A B : Fin 3 → Module.End ℂ X} (α β : ℂ) (hA : IsVectorOp J A) (hB : IsVectorOp J B) :
    IsVectorOp J (fun i => α • A i + β • B i) := by
  obtain ⟨a0, a1, a2⟩ := hA
  obtain ⟨b0, b1, b2⟩ := hB
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩ <;>
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  · linear_combination (norm := module) α • a0 a + β • b0 a
  · linear_combination (norm := module) α • a1 a + β • b1 a
  · linear_combination (norm := module) α • a2 a + β • b2 a

private lemma totalOp_eq (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) (i : Fin 3) :
    totalOp ρL ρS i = (angComp ρL i).rTensor W + (angComp ρS i).lTensor V := by
  fin_cases i <;> rfl

private lemma comm_rTensor (A C : Module.End ℂ V) (B : Module.End ℂ W) :
    (A.rTensor W + B.lTensor V) * C.rTensor W - C.rTensor W * (A.rTensor W + B.lTensor V) =
      (A * C - C * A).rTensor W := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, TensorProduct.sub_tmul]
  abel

private lemma comm_lTensor (A : Module.End ℂ V) (B D : Module.End ℂ W) :
    (A.rTensor W + B.lTensor V) * D.lTensor V - D.lTensor V * (A.rTensor W + B.lTensor V) =
      (B * D - D * B).lTensor V := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, TensorProduct.tmul_sub]
  abel

private lemma isVectorOp_orbitalOp (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) : IsVectorOp (totalOp ρL ρS) (orbitalOp ρL W) := by
  obtain ⟨h0, h1, h2⟩ := isVectorOp_angComp ρL
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩ <;> simp only [totalOp_eq, orbitalOp]
  · rw [comm_rTensor, h0, LinearMap.rTensor_zero]
  · rw [comm_rTensor, h1, LinearMap.rTensor_smul]
  · rw [comm_rTensor, h2, LinearMap.rTensor_neg, LinearMap.rTensor_smul]

private lemma isVectorOp_spinOp (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) : IsVectorOp (totalOp ρL ρS) (spinOp V ρS) := by
  obtain ⟨h0, h1, h2⟩ := isVectorOp_angComp ρS
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩ <;> simp only [totalOp_eq, spinOp]
  · rw [comm_lTensor, h0, LinearMap.lTensor_zero]
  · rw [comm_lTensor, h1, LinearMap.lTensor_smul]
  · rw [comm_lTensor, h2, LinearMap.lTensor_neg, LinearMap.lTensor_smul]

/-- **The magnetic moment is a vector operator.** `μ = g_L L + g_S S` satisfies
`[J_a, μ_b] = i ε_{abc} μ_c` for the total angular momentum `J = L + S`. -/
theorem isVectorOp_magMoment (gL gS : ℝ) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) :
    IsVectorOp (totalOp ρL ρS) (magMoment gL gS ρL ρS) :=
  isVectorOp_add_smul (gL : ℂ) (gS : ℂ) (isVectorOp_orbitalOp ρL ρS) (isVectorOp_spinOp ρL ρS)

/-- Fin 3 index arithmetic for the cyclic triples `(p, p+1, p+2)`. -/
private lemma fin3_add (p : Fin 3) :
    p + 1 + 1 = p + 2 ∧ p + 1 + 2 = p ∧ p + 2 + 1 = p ∧ p + 2 + 2 = p + 1 := by
  fin_cases p <;> decide

private lemma vec_rules {X : Type*} [AddCommGroup X] [Module ℂ X]
    {J T : Fin 3 → Module.End ℂ X} (hT : IsVectorOp J T) (p q r : Fin 3)
    (hq : q = p + 1) (hr : r = p + 2) :
    (∀ v, J p (T p v) = T p (J p v)) ∧
      (∀ v, J q (T p v) = T p (J q v) + (-(Complex.I • T r)) v) ∧
      (∀ v, J r (T p v) = T p (J r v) + (Complex.I • T q) v) ∧
      (∀ v, J q (T r v) = T r (J q v) + (Complex.I • T p) v) ∧
      (∀ v, J r (T q v) = T q (J r v) + (-(Complex.I • T p)) v) := by
  subst hq hr
  obtain ⟨h0, h1, h2⟩ := hT
  obtain ⟨e3, e4, e1, e2⟩ := fin3_add p
  have hrp := h1 (p + 2)
  rw [e1, e2] at hrp
  have hqr := h1 (p + 1)
  rw [e3, e4] at hqr
  have hrq := h2 (p + 1)
  rw [e3, e4] at hrq
  refine ⟨fun v => ?_, fun v => apply_of_comm (h2 p) v, fun v => apply_of_comm hrp v,
    fun v => apply_of_comm hqr v, fun v => apply_of_comm hrq v⟩
  rw [apply_of_comm (h0 p) v, LinearMap.zero_apply, add_zero]

/-- The commutator `[J², T_p] = 2i (T × J)_p + 2 T_p` applied to a vector. -/
private lemma cross_comm {X : Type*} [AddCommGroup X] [Module ℂ X]
    (J T : Fin 3 → Module.End ℂ X) (p q r : Fin 3)
    (rpp : ∀ v, J p (T p v) = T p (J p v))
    (rqp : ∀ v, J q (T p v) = T p (J q v) + (-(Complex.I • T r)) v)
    (rrp : ∀ v, J r (T p v) = T p (J r v) + (Complex.I • T q) v)
    (rqr : ∀ v, J q (T r v) = T r (J q v) + (Complex.I • T p) v)
    (rrq : ∀ v, J r (T q v) = T q (J r v) + (-(Complex.I • T p)) v) (v : X) :
    J p (J p (T p v)) + J q (J q (T p v)) + J r (J r (T p v)) =
      T p (J p (J p v)) + T p (J q (J q v)) + T p (J r (J r v)) +
        (2 : ℂ) • (Complex.I • (T q (J r v) - T r (J q v)) + T p v) := by
  simp only [rpp, rqp, rrp, rqr, rrq, LinearMap.neg_apply, LinearMap.smul_apply, map_add,
    map_neg, map_smul, smul_add, smul_neg, I_smul_I_smul]
  module

private lemma sum3_cyc {X : Type*} [AddCommGroup X] (f : Fin 3 → X) (p q r : Fin 3)
    (hq : q = p + 1) (hr : r = p + 2) : ∑ a, f a = f p + f q + f r := by
  subst hq hr
  rw [Fin.sum_univ_three]
  fin_cases p
  · rfl
  · show f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    abel
  · show f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    abel

private lemma sumMul_apply {X : Type*} [AddCommGroup X] [Module ℂ X]
    (A B : Fin 3 → Module.End ℂ X) (p q r : Fin 3) (hq : q = p + 1) (hr : r = p + 2) (v : X) :
    (∑ a, A a * B a) v = A p (B p v) + A q (B q v) + A r (B r v) := by
  rw [LinearMap.sum_apply]
  simp only [mul_apply_eq_comp]
  exact sum3_cyc (fun a => A a (B a v)) p q r hq hr

/-- The compression of the double cross product: `π (T × J)_p = i π T_p` on the multiplet. -/
private lemma star_of_cross {X : Type*} [AddCommGroup X] [Module ℂ X]
    (J T : Fin 3 → Module.End ℂ X) (p q r : Fin 3) (M : Submodule ℂ X) (lam : ℂ)
    (hcross : ∀ v, J p (J p (T p v)) + J q (J q (T p v)) + J r (J r (T p v)) =
      T p (J p (J p v)) + T p (J q (J q v)) + T p (J r (J r v)) +
        (2 : ℂ) • (Complex.I • (T q (J r v) - T r (J q v)) + T p v))
    (hJsq : ∀ ψ ∈ M, J p (J p ψ) + J q (J q ψ) + J r (J r ψ) = lam • ψ)
    (π : Module.End ℂ X) (hπM : ∀ v, π v ∈ M)
    (hπJ : ∀ v, π (J p (J p v) + J q (J q v) + J r (J r v)) =
      J p (J p (π v)) + J q (J q (π v)) + J r (J r (π v))) :
    ∀ ψ ∈ M, π (T q (J r ψ)) - π (T r (J q ψ)) = Complex.I • π (T p ψ) := by
  intro ψ hψ
  have e1 := hπJ (T p ψ)
  rw [hJsq _ (hπM _), map_add, map_add] at e1
  have e2 := congrArg (fun w => π (T p w)) (hJsq ψ hψ)
  simp only [map_add, map_smul] at e2
  have h2 := congrArg π (hcross ψ)
  simp only [map_add, map_sub, map_smul] at h2
  have k : Complex.I • (π (T q (J r ψ)) - π (T r (J q ψ))) + π (T p ψ) = 0 := by
    linear_combination (norm := module) (-(1 / 2 : ℂ)) • h2 + (1 / 2 : ℂ) • e1 -
      (1 / 2 : ℂ) • e2
  have k2 := congrArg (fun w => Complex.I • w) k
  simp only [smul_add, smul_zero, I_smul_I_smul] at k2
  linear_combination (norm := module) (-1 : ℂ) • k2

/-- The projection step for one component `p` of the cyclic triple `(p, q, r)`. -/
private lemma proj_triple {X : Type*} [AddCommGroup X] [Module ℂ X]
    (J T : Fin 3 → Module.End ℂ X) (p q r : Fin 3) (M : Submodule ℂ X) (lam c : ℂ)
    (π : Module.End ℂ X)
    (sq : ∀ ψ ∈ M, π (T r (J p ψ)) - π (T p (J r ψ)) = Complex.I • π (T q ψ))
    (sr : ∀ ψ ∈ M, π (T p (J q ψ)) - π (T q (J p ψ)) = Complex.I • π (T r ψ))
    (jpq : ∀ v, J p (J q v) = J q (J p v) + (Complex.I • J r) v)
    (jpr : ∀ v, J p (J r v) = J r (J p v) + (-(Complex.I • J q)) v)
    (hInv : ∀ i, ∀ ψ ∈ M, J i ψ ∈ M)
    (hJsq : ∀ ψ ∈ M, J p (J p ψ) + J q (J q ψ) + J r (J r ψ) = lam • ψ)
    (hTJ : ∀ ψ ∈ M, T p (J p ψ) + T q (J q ψ) + T r (J r ψ) = c • ψ)
    (hπ : ∀ ψ ∈ M, π ψ = ψ) :
    ∀ ψ ∈ M, lam • π (T p ψ) = c • J p ψ := by
  intro ψ hψ
  have E2 := sq (J r ψ) (hInv r ψ hψ)
  have E3 := sr (J q ψ) (hInv q ψ hψ)
  have E4 := congrArg (fun w => π (T r w)) (jpr ψ)
  simp only [map_add, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply] at E4
  have E5 := congrArg (fun w => π (T q w)) (jpq ψ)
  simp only [map_add, map_smul, LinearMap.smul_apply] at E5
  have e6 := congrArg (fun w => π (T p w)) (hJsq ψ hψ)
  simp only [map_add, map_smul] at e6
  have e7 := congrArg π (hTJ (J p ψ) (hInv p ψ hψ))
  simp only [map_add, map_smul, hπ _ (hInv p ψ hψ)] at e7
  linear_combination (norm := module) (-1 : ℂ) • e6 + e7 - E2 + E4 + E3 + E5

/-- **Projection theorem on a multiplet.** Let `J` be an angular momentum (a vector operator for
itself) and `T` a vector operator on a complex vector space. Let `M` be a `J`-invariant subspace
on which `J² = Σ_a J_a J_a` acts as the scalar `λ` and `T · J = Σ_a T_a J_a` acts as the scalar
`c`, and let `π` be a projector onto `M` (identity on `M`, range in `M`) that commutes with `J²`.
Then the compression of `T` is proportional to `J`: `λ π T_i ψ = c J_i ψ` for `ψ ∈ M`, so for
`λ ≠ 0`, `π T_i ψ = (⟨T · J⟩/λ) J_i ψ`. Irreducibility of `M` is not needed. -/
theorem projection_theorem_multiplet {X : Type*} [AddCommGroup X] [Module ℂ X]
    (J T : Fin 3 → Module.End ℂ X) (hJ : IsVectorOp J J) (hT : IsVectorOp J T)
    (M : Submodule ℂ X) (hInv : ∀ i, ∀ ψ ∈ M, J i ψ ∈ M) (lam c : ℂ)
    (hJsq : ∀ ψ ∈ M, (∑ a, J a * J a) ψ = lam • ψ)
    (hTJ : ∀ ψ ∈ M, (∑ a, T a * J a) ψ = c • ψ)
    (π : Module.End ℂ X) (hπ : ∀ ψ ∈ M, π ψ = ψ) (hπM : ∀ v, π v ∈ M)
    (hπJ : π * (∑ a, J a * J a) = (∑ a, J a * J a) * π) :
    ∀ i, ∀ ψ ∈ M, lam • π (T i ψ) = c • J i ψ := by
  have star : ∀ p q r : Fin 3, q = p + 1 → r = p + 2 →
      ∀ ψ ∈ M, π (T q (J r ψ)) - π (T r (J q ψ)) = Complex.I • π (T p ψ) := by
    intro p q r hq hr
    obtain ⟨rpp, rqp, rrp, rqr, rrq⟩ := vec_rules hT p q r hq hr
    refine star_of_cross J T p q r M lam (cross_comm J T p q r rpp rqp rrp rqr rrq) ?_ π hπM ?_
    · intro ψ hψ
      rw [← sumMul_apply J J p q r hq hr]
      exact hJsq ψ hψ
    · intro v
      have h := congrArg (fun A : Module.End ℂ X => A v) hπJ
      simp only [mul_apply_eq_comp, sumMul_apply J J p q r hq hr] at h
      exact h
  intro i ψ hψ
  obtain ⟨e3, e4, e1, e2⟩ := fin3_add i
  have jpq : ∀ v, J i (J (i + 1) v) = J (i + 1) (J i v) + (Complex.I • J (i + 2)) v :=
    fun v => apply_of_comm (hJ.2.1 i) v
  have hpr := hJ.2.2 (i + 2)
  rw [e1, e2] at hpr
  have jpr : ∀ v, J i (J (i + 2) v) = J (i + 2) (J i v) + (-(Complex.I • J (i + 1))) v :=
    fun v => apply_of_comm hpr v
  refine proj_triple J T i (i + 1) (i + 2) M lam c π
    (star (i + 1) (i + 2) i e3.symm e4.symm) (star (i + 2) i (i + 1) e1.symm e2.symm)
    jpq jpr hInv ?_ ?_ hπ ψ hψ
  · intro φ hφ
    rw [← sumMul_apply J J i (i + 1) (i + 2) rfl rfl]
    exact hJsq φ hφ
  · intro φ hφ
    rw [← sumMul_apply T J i (i + 1) (i + 2) rfl rfl]
    exact hTJ φ hφ

/-- **Landé `g`-factor on a multiplet (projection theorem proved).** Let `M` be a multiplet of
the coupled space, invariant under `J`, on which `J²`, `L²`, `S²` act as `J(J+1)`, `L(L+1)`,
`S(S+1)` with `J(J+1) ≠ 0`, and let `π` be a projector onto `M` (identity on `M`, range in `M`)
that commutes with `J²`. Then the compression of `μ = g_L L + g_S S` to `M` is `g_J J`:
`π μ_i ψ = g_J J_i ψ` for every `ψ ∈ M` and every component `i`. -/
theorem lande_g_multiplet (gL gS j l s : ℝ) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) (M : Submodule ℂ (V ⊗[ℂ] W))
    (hJsq : ∀ ψ ∈ M, (tensor ρL ρS).Jsq ψ = ((j * (j + 1) : ℝ) : ℂ) • ψ)
    (hLsq : ∀ ψ ∈ M, ρL.Jsq.rTensor W ψ = ((l * (l + 1) : ℝ) : ℂ) • ψ)
    (hSsq : ∀ ψ ∈ M, ρS.Jsq.lTensor V ψ = ((s * (s + 1) : ℝ) : ℂ) • ψ)
    (hInv : ∀ i, ∀ ψ ∈ M, totalOp ρL ρS i ψ ∈ M) (hj : j * (j + 1) ≠ 0)
    (π : Module.End ℂ (V ⊗[ℂ] W)) (hπ : ∀ ψ ∈ M, π ψ = ψ) (hπM : ∀ v, π v ∈ M)
    (hπJ : π * (tensor ρL ρS).Jsq = (tensor ρL ρS).Jsq * π) :
    ∀ i, ∀ ψ ∈ M, π (magMoment gL gS ρL ρS i ψ) =
      (landeGFactor gL gS j l s : ℂ) • totalOp ρL ρS i ψ := by
  intro i ψ hψ
  have hsq : ∑ a, totalOp ρL ρS a * totalOp ρL ρS a = (tensor ρL ρS).Jsq := by
    simp [Jsq, totalOp, angComp, Fin.sum_univ_three]
  set lam : ℂ := ((j * (j + 1) : ℝ) : ℂ) with hlam
  set c : ℂ := ((gL : ℂ) * (lam + ((l * (l + 1) : ℝ) : ℂ) - ((s * (s + 1) : ℝ) : ℂ)) +
      (gS : ℂ) * (lam + ((s * (s + 1) : ℝ) : ℂ) - ((l * (l + 1) : ℝ) : ℂ))) / 2 with hc
  have hTJ : ∀ φ ∈ M, (∑ a, magMoment gL gS ρL ρS a * totalOp ρL ρS a) φ = c • φ := by
    intro φ hφ
    have h := congrArg (fun A : Module.End ℂ (V ⊗[ℂ] W) => A φ)
      (magMoment_dot_total gL gS ρL ρS)
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, hJsq φ hφ,
      hLsq φ hφ, hSsq φ hφ] at h
    change dotTotal (magMoment gL gS ρL ρS) ρL ρS φ = c • φ
    rw [hc]
    linear_combination (norm := module) (1 / 2 : ℂ) • h
  have key := projection_theorem_multiplet (totalOp ρL ρS) (magMoment gL gS ρL ρS)
    (isVectorOp_angComp (tensor ρL ρS)) (isVectorOp_magMoment gL gS ρL ρS) M hInv lam c
    (fun φ hφ => by rw [hsq]; exact hJsq φ hφ) hTJ π hπ hπM (by rw [hsq]; exact hπJ) i ψ hψ
  have hj' : (j : ℂ) * ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast hj
  have hl : lam ≠ 0 := by rw [hlam]; push_cast; exact hj'
  have hg : (landeGFactor gL gS j l s : ℂ) * lam = c := by
    have hj0 : (j : ℂ) ≠ 0 := left_ne_zero_of_mul hj'
    have hj1 : (j : ℂ) + 1 ≠ 0 := right_ne_zero_of_mul hj'
    rw [hc, hlam, landeGFactor]
    push_cast
    field_simp
    ring
  calc π (magMoment gL gS ρL ρS i ψ)
      = lam⁻¹ • (lam • π (magMoment gL gS ρL ρS i ψ)) := by
        rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
    _ = lam⁻¹ • (c • totalOp ρL ρS i ψ) := by rw [key]
    _ = (landeGFactor gL gS j l s : ℂ) • totalOp ρL ρS i ψ := by
        rw [smul_smul, ← hg, mul_comm, mul_inv_cancel_right₀ hl]

/-- **Zeeman matrix elements on a multiplet.** Under the hypotheses of `lande_g_multiplet`, a
state `ψ ∈ M` with `J_z ψ = m ψ` satisfies `π μ_z ψ = g_J m ψ`, i.e. `⟨J m|μ_z|J m⟩ = g_J m`. -/
theorem zeeman_multiplet (gL gS j l s : ℝ) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) (M : Submodule ℂ (V ⊗[ℂ] W))
    (hJsq : ∀ ψ ∈ M, (tensor ρL ρS).Jsq ψ = ((j * (j + 1) : ℝ) : ℂ) • ψ)
    (hLsq : ∀ ψ ∈ M, ρL.Jsq.rTensor W ψ = ((l * (l + 1) : ℝ) : ℂ) • ψ)
    (hSsq : ∀ ψ ∈ M, ρS.Jsq.lTensor V ψ = ((s * (s + 1) : ℝ) : ℂ) • ψ)
    (hInv : ∀ i, ∀ ψ ∈ M, totalOp ρL ρS i ψ ∈ M) (hj : j * (j + 1) ≠ 0)
    (π : Module.End ℂ (V ⊗[ℂ] W)) (hπ : ∀ ψ ∈ M, π ψ = ψ) (hπM : ∀ v, π v ∈ M)
    (hπJ : π * (tensor ρL ρS).Jsq = (tensor ρL ρS).Jsq * π)
    (m : ℝ) (ψ : V ⊗[ℂ] W) (hψM : ψ ∈ M) (hm : (tensor ρL ρS).Jz ψ = (m : ℂ) • ψ) :
    π (magMoment gL gS ρL ρS 2 ψ) = ((landeGFactor gL gS j l s * m : ℝ) : ℂ) • ψ := by
  rw [lande_g_multiplet gL gS j l s ρL ρS M hJsq hLsq hSsq hInv hj π hπ hπM hπJ 2 ψ hψM]
  simp only [totalOp, angComp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [hm, smul_smul]
  push_cast
  rfl

end

end Coelestis.AMOPhysics
