import CoelestisShared.Physlib.QuantumMechanics
import CoelestisStatements.NuclearPhysics.SchmidtLines

/-!
# AM-01 · Landé g-factor from the projection theorem (statement)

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

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AMOPhysics/LandeFactor.lean` under the same names.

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
  sorry

/-- **`S · J = (J² + S² − L²)/2`** as an operator identity on `V ⊗ W`. -/
theorem spin_dot_total (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) :
    (2 : ℂ) • dotTotal (spinOp V ρS) ρL ρS =
      (tensor ρL ρS).Jsq + ρS.Jsq.lTensor V - ρL.Jsq.rTensor W := by
  sorry

/-- **`μ · J`** for `μ = g_L L + g_S S`:
`2 μ · J = g_L (J² + L² − S²) + g_S (J² + S² − L²)`. -/
theorem magMoment_dot_total (gL gS : ℝ) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) :
    (2 : ℂ) • dotTotal (magMoment gL gS ρL ρS) ρL ρS =
      (gL : ℂ) • ((tensor ρL ρS).Jsq + ρL.Jsq.rTensor W - ρS.Jsq.lTensor V) +
        (gS : ℂ) • ((tensor ρL ρS).Jsq + ρS.Jsq.lTensor V - ρL.Jsq.rTensor W) := by
  sorry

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
  sorry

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
  sorry

/-- With `g_L = 1`, `g_S = 2`:
`g_J = 1 + [J(J+1) + S(S+1) − L(L+1)]/(2J(J+1))`. -/
theorem landeGFactor_electron (j l s : ℝ) (hj : j * (j + 1) ≠ 0) :
    landeGFactor 1 2 j l s =
      1 + (j * (j + 1) + s * (s + 1) - l * (l + 1)) / (2 * j * (j + 1)) := by
  sorry

/-- `S = 0` (so `J = L`): `g_J = 1`. -/
theorem landeGFactor_spinless (j : ℝ) (hj : j * (j + 1) ≠ 0) : landeGFactor 1 2 j j 0 = 1 := by
  sorry

/-- `L = 0` (so `J = S`): `g_J = 2`. -/
theorem landeGFactor_orbitless (j : ℝ) (hj : j * (j + 1) ≠ 0) : landeGFactor 1 2 j 0 j = 2 := by
  sorry

/-- `²P_{1/2}` (`L = 1`, `S = 1/2`, `J = 1/2`): `g_J = 2/3`. -/
theorem landeGFactor_2P_half : landeGFactor 1 2 (1 / 2) 1 (1 / 2) = 2 / 3 := by
  sorry

/-- `²P_{3/2}` (`L = 1`, `S = 1/2`, `J = 3/2`): `g_J = 4/3`. -/
theorem landeGFactor_2P_three_halves : landeGFactor 1 2 (3 / 2) 1 (1 / 2) = 4 / 3 := by
  sorry

/-- **Agreement with NP-08.** The spin-½ Landé factor `landeG g_l g_s l j` of
`Coelestis.NuclearPhysics` (Schmidt lines) is `landeGFactor` at `S = 1/2`. -/
theorem landeG_eq_landeGFactor (gl gs l j : ℝ) :
    Coelestis.NuclearPhysics.landeG gl gs l j = landeGFactor gl gs j l (1 / 2) := by
  sorry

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
  sorry

/-- **Projection theorem with its scalar.** Every vector operator `T` on the spin-`j` multiplet
`V(2j)` (`n = 2j`) is `c • J` (Physlib's `IsTensorOperator.exists_eq_smul_sl2Operator`), and
`T · J = c j(j+1)`, i.e. `c = ⟨T · J⟩/(j(j+1))`. -/
theorem projection_theorem_scalar {n : ℕ}
    {T : StandardSl2Module ℂ 2 →ₗ[ℂ] StandardSl2Module ℂ n →ₗ[ℂ] StandardSl2Module ℂ n}
    (hT : IsTensorOperator T) :
    ∃ c : ℂ, T = c • sl2Operator n ∧
      vectorDotJ T = (c * ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1))) • 1 := by
  sorry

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

/-- **The magnetic moment is a vector operator.** `μ = g_L L + g_S S` satisfies
`[J_a, μ_b] = i ε_{abc} μ_c` for the total angular momentum `J = L + S`. -/
theorem isVectorOp_magMoment (gL gS : ℝ) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) :
    IsVectorOp (totalOp ρL ρS) (magMoment gL gS ρL ρS) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end

end Coelestis.AMOPhysics
