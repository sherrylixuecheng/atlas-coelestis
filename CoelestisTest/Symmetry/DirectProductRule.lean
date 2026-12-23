import Coelestis.Symmetry.DirectProductRule

/-!
# Tests for SY-14 (direct-product selection rule)

* The parity group `ℤˣ = {+1, -1}` (identity `E` and inversion `i`) acting on a two-level system
  `H = ℂ²` (Euclidean inner product) by `U(g) = diag(1, g)`: the first basis state is even (`g`),
  the second odd (`u`). `U` is unitary.
* An odd operator: the "dipole" family `O(w) = w σ_x` labelled by the sign representation
  `ρ_b(g) = g` on `ℂ`; it satisfies `U(g) O(w) = O(ρ_b(g) w) U(g)`.
* Known answers: the characters of the even line, the odd line and the sign representation; the
  trivial multiplicity `(1/2) ∑_g conj χ_a χ_b χ_c` is `0` for (even, odd, even) and `1` for
  (even, odd, odd).
* Laporte (SY-06) recovered from SY-14.4: an odd operator has no matrix element between two even
  states, `⟪a, O(w) c⟫ = 0`; the rule is not vacuous, since the even–odd element
  `⟪e₀, O(1) e₁⟫ = 1` is nonzero, consistent with multiplicity `1`.
* Non-vacuity: all hypotheses of SY-14.4 hold together here with a nonzero operator family;
  SY-14.1–SY-14.3 are instantiated for (trivial, sign, trivial) on `ℂ`. In SY-14.3 the zero map
  is necessarily the only equivariant map; as a contrast, for (trivial, trivial, trivial) the
  multiplicity is `1` and the nonzero multiplication map `ℂ ⊗ ℂ → ℂ` is equivariant, so the
  multiplicity hypothesis cannot be dropped.
-/

set_option autoImplicit false

namespace Coelestis.Symmetry.Test.DirectProductRule

open Module Representation TensorProduct Coelestis.Symmetry

/-- The two-level space `ℂ²` with its Euclidean inner product. -/
private abbrev H2 := EuclideanSpace ℂ (Fin 2)

/-- The parity `±1` of `g ∈ ℤˣ`, as a complex number. -/
private def parity (g : ℤˣ) : ℂ := ((g : ℤ) : ℂ)

private theorem parity_mul (g h : ℤˣ) : parity (g * h) = parity g * parity h := by
  simp [parity]

private theorem parity_sq (g : ℤˣ) : parity g * parity g = 1 := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [parity]

private theorem star_parity (g : ℤˣ) : starRingEnd ℂ (parity g) = parity g := by
  simp [parity]

/-- `diag(1, s)` on `ℂ²`. -/
private noncomputable def diagOp (s : ℂ) : H2 →ₗ[ℂ] H2 where
  toFun v := WithLp.toLp 2 ![v 0, s * v 1]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp; ring

/-- Inversion acting on a two-level system: `U(g) = diag(1, g)`. -/
private noncomputable def inversionRep : Representation ℂ ℤˣ H2 where
  toFun g := diagOp (parity g)
  map_one' := by ext v i; fin_cases i <;> simp [diagOp, parity]
  map_mul' g h := by ext v i; fin_cases i <;> simp [diagOp, parity_mul]; ring

private theorem inversionRep_apply (g : ℤˣ) (v : H2) : inversionRep g v = diagOp (parity g) v := rfl

/-- `U` is unitary. -/
private theorem inversionRep_unitary (g : ℤˣ) (x y : H2) :
    inner ℂ (inversionRep g x) (inversionRep g y) = inner ℂ x y := by
  simp [inversionRep_apply, diagOp, PiLp.inner_apply, Fin.sum_univ_two]
  rw [mul_mul_mul_comm, star_parity, parity_sq, one_mul]

/-- The sign (odd) representation of `ℤˣ` on `ℂ`: `ρ_b(g) = g`. -/
private noncomputable def signRep : Representation ℂ ℤˣ ℂ where
  toFun g := parity g • LinearMap.id
  map_one' := by ext; simp [parity]
  map_mul' g h := by ext; simp [parity_mul, mul_comm]

/-- `σ_x`, coupling the even and odd states. -/
private noncomputable def sigmaX : H2 →ₗ[ℂ] H2 where
  toFun v := WithLp.toLp 2 ![v 1, v 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- The odd operator family `O(w) = w σ_x`. -/
private noncomputable def dipole : ℂ →ₗ[ℂ] H2 →ₗ[ℂ] H2 := LinearMap.smulRight LinearMap.id sigmaX

/-- `O` transforms as the sign representation: `U(g) O(w) = O(g w) U(g)`. -/
private theorem dipole_odd (g : ℤˣ) (w : ℂ) :
    inversionRep g ∘ₗ dipole w = dipole (signRep g w) ∘ₗ inversionRep g := by
  ext v i
  simp only [inversionRep, signRep, MonoidHom.coe_mk, OneHom.coe_mk]
  fin_cases i <;> simp [dipole, sigmaX, diagOp]
  · linear_combination (-(w * v 1)) * parity_sq g
  · ring

/-- The even and odd basis states. -/
private noncomputable def e₀ : H2 := EuclideanSpace.single 0 1
private noncomputable def e₁ : H2 := EuclideanSpace.single 1 1

private theorem inversionRep_e₀ (g : ℤˣ) : inversionRep g e₀ = e₀ := by
  ext i; fin_cases i <;> simp [inversionRep_apply, diagOp, e₀]

private theorem inversionRep_e₁ (g : ℤˣ) : inversionRep g e₁ = parity g • e₁ := by
  ext i; fin_cases i <;> simp [inversionRep_apply, diagOp, e₁]

/-- The even line `ℂ e₀` as a subrepresentation. -/
private noncomputable def evenLine : Subrepresentation inversionRep :=
  ⟨ℂ ∙ e₀, fun g v hv => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, inversionRep_e₀]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩

/-- The odd line `ℂ e₁` as a subrepresentation. -/
private noncomputable def oddLine : Subrepresentation inversionRep :=
  ⟨ℂ ∙ e₁, fun g v hv => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, inversionRep_e₁, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩

private theorem e₀_ne_zero : e₀ ≠ 0 := by
  intro h; have := congrArg (fun v : H2 => v 0) h; simp [e₀] at this

private theorem e₁_ne_zero : e₁ ≠ 0 := by
  intro h; have := congrArg (fun v : H2 => v 1) h; simp [e₁] at this

/-- Known answer: the even line has character `χ(g) = 1`. -/
private theorem char_evenLine (g : ℤˣ) : evenLine.toRepresentation.character g = 1 := by
  have hid : evenLine.toRepresentation g = LinearMap.id := by
    refine LinearMap.ext fun ⟨v, hv⟩ => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    apply Subtype.ext
    change inversionRep g (c • e₀) = c • e₀
    rw [map_smul, inversionRep_e₀]
  rw [Representation.character, hid, LinearMap.trace_id]
  change ((finrank ℂ (ℂ ∙ e₀) : ℕ) : ℂ) = 1
  rw [finrank_span_singleton e₀_ne_zero, Nat.cast_one]

/-- Known answer: the odd line has character `χ(g) = g`. -/
private theorem char_oddLine (g : ℤˣ) : oddLine.toRepresentation.character g = parity g := by
  have hsc : oddLine.toRepresentation g = parity g • LinearMap.id := by
    refine LinearMap.ext fun ⟨v, hv⟩ => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    apply Subtype.ext
    change inversionRep g (c • e₁) = parity g • c • e₁
    rw [map_smul, inversionRep_e₁, smul_comm]
  rw [Representation.character, hsc, map_smul, LinearMap.trace_id]
  change parity g * ((finrank ℂ (ℂ ∙ e₁) : ℕ) : ℂ) = parity g
  rw [finrank_span_singleton e₁_ne_zero, Nat.cast_one, mul_one]

/-- Known answer: the sign representation has character `χ(g) = g`. -/
private theorem char_signRep (g : ℤˣ) : signRep.character g = parity g := by
  simp [Representation.character, signRep]

/-- Known answer: for (even, odd, even) the trivial multiplicity is `0`. -/
private theorem mult_even_odd_even :
    (Fintype.card ℤˣ : ℂ)⁻¹ * ∑ g : ℤˣ, starRingEnd ℂ (evenLine.toRepresentation.character g) *
      signRep.character g * evenLine.toRepresentation.character g = 0 := by
  simp [char_evenLine, char_signRep, parity]

/-- Known answer: for (even, odd, odd) the trivial multiplicity is `1`. -/
private theorem mult_even_odd_odd :
    (Fintype.card ℤˣ : ℂ)⁻¹ * ∑ g : ℤˣ, starRingEnd ℂ (evenLine.toRepresentation.character g) *
      signRep.character g * oddLine.toRepresentation.character g = 1 := by
  simp [char_evenLine, char_oddLine, char_signRep, parity]
  norm_num

/-- **Laporte (SY-06) from SY-14.4.** An odd operator has no matrix elements between two even
states. -/
private theorem laporte_even_even {a c : H2} (ha : a ∈ evenLine) (hc : c ∈ evenLine) (w : ℂ) :
    inner ℂ a (dipole w c) = 0 :=
  inner_eq_zero_of_sum_char_eq_zero inversionRep inversionRep_unitary evenLine evenLine signRep
    dipole dipole_odd mult_even_odd_even ha hc w

/-- Non-vacuity: the operator family is not zero, and the allowed even–odd matrix element is
`⟪e₀, O(1) e₁⟫ = 1`. -/
private theorem dipole_even_odd : inner ℂ e₀ (dipole 1 e₁) = 1 := by
  simp [dipole, sigmaX, e₀, e₁, PiLp.inner_apply]

private theorem dipole_ne_zero : dipole ≠ 0 := by
  intro h
  have := dipole_even_odd
  rw [h] at this
  simp at this

private theorem e₀_mem_evenLine : e₀ ∈ evenLine := Submodule.mem_span_singleton_self _

/-- Known answer: `⟪e₀, O(w) e₀⟫ = 0` by SY-14.4. -/
private theorem dipole_e₀_e₀ (w : ℂ) : inner ℂ e₀ (dipole w e₀) = 0 :=
  laporte_even_even e₀_mem_evenLine e₀_mem_evenLine w

/-! ### SY-14.1–SY-14.3 on (trivial, sign, trivial) over `ℂ` -/

/-- Known answer: the trivial representation on `ℂ` has character `1`. -/
private theorem char_trivial (g : ℤˣ) : (Representation.trivial ℂ ℤˣ ℂ).character g = 1 := by
  have h1 : Representation.trivial ℂ ℤˣ ℂ g = LinearMap.id :=
    LinearMap.ext fun v => Representation.trivial_apply (k := ℂ) (V := ℂ) g v
  rw [Representation.character, h1, LinearMap.trace_id, finrank_self, Nat.cast_one]

private theorem mult_triv_sign_triv :
    (Fintype.card ℤˣ : ℂ)⁻¹ * ∑ g : ℤˣ,
      starRingEnd ℂ ((Representation.trivial ℂ ℤˣ ℂ).character g) * signRep.character g *
        (Representation.trivial ℂ ℤˣ ℂ).character g = 0 := by
  simp [char_trivial, char_signRep, parity]

/-- SY-14.1 known answer: `ℂ* ⊗ (sign ⊗ ℂ)` has no invariants (dimension `0`). -/
private theorem finrank_invariants_triv_sign_triv :
    finrank ℂ (invariants (V := Dual ℂ ℂ ⊗[ℂ] (ℂ ⊗[ℂ] ℂ))
      (tprod (dual (Representation.trivial ℂ ℤˣ ℂ)) (tprod signRep
        (Representation.trivial ℂ ℤˣ ℂ)))) = 0 := by
  have h := sum_star_char_mul_char_mul_char_eq_finrank_invariants
    (Representation.trivial ℂ ℤˣ ℂ) signRep (Representation.trivial ℂ ℤˣ ℂ)
  rw [mult_triv_sign_triv] at h
  exact_mod_cast h.symm

/-- SY-14.2 instance. -/
private theorem invariants_triv_sign_triv :
    invariants (V := Dual ℂ ℂ ⊗[ℂ] (ℂ ⊗[ℂ] ℂ))
      (tprod (dual (Representation.trivial ℂ ℤˣ ℂ)) (tprod signRep
        (Representation.trivial ℂ ℤˣ ℂ))) = ⊥ :=
  invariants_dual_tprod_eq_bot _ _ _ mult_triv_sign_triv

/-- SY-14.3 instance: the zero map satisfies the equivariance hypothesis, and any map that does is
zero. -/
private theorem eq_zero_triv_sign_triv (f : ℂ ⊗[ℂ] ℂ →ₗ[ℂ] ℂ)
    (hEquiv : ∀ g, f ∘ₗ tprod signRep (Representation.trivial ℂ ℤˣ ℂ) g =
      Representation.trivial ℂ ℤˣ ℂ g ∘ₗ f) : f = 0 :=
  eq_zero_of_comp_tprod_eq _ _ _ mult_triv_sign_triv f hEquiv

private theorem zero_comp_tprod (g : ℤˣ) :
    (0 : ℂ ⊗[ℂ] ℂ →ₗ[ℂ] ℂ) ∘ₗ tprod signRep (Representation.trivial ℂ ℤˣ ℂ) g =
      Representation.trivial ℂ ℤˣ ℂ g ∘ₗ 0 := by
  simp

/-- Known answer: for (trivial, trivial, trivial) the trivial multiplicity is `1`. -/
private theorem mult_triv_triv_triv :
    (Fintype.card ℤˣ : ℂ)⁻¹ * ∑ g : ℤˣ,
      starRingEnd ℂ ((Representation.trivial ℂ ℤˣ ℂ).character g) *
        (Representation.trivial ℂ ℤˣ ℂ).character g *
        (Representation.trivial ℂ ℤˣ ℂ).character g = 1 := by
  norm_num [char_trivial]

/-- Contrast for SY-14.3: with multiplicity `1` a nonzero equivariant map exists. -/
example : ∃ f : ℂ ⊗[ℂ] ℂ →ₗ[ℂ] ℂ, f ≠ 0 ∧
    ∀ g, f ∘ₗ tprod (Representation.trivial ℂ ℤˣ ℂ) (Representation.trivial ℂ ℤˣ ℂ) g =
      Representation.trivial ℂ ℤˣ ℂ g ∘ₗ f := by
  refine ⟨(TensorProduct.lid ℂ ℂ).toLinearMap, ?_, fun g => ?_⟩
  · intro h
    have h1 := LinearMap.congr_fun h ((1 : ℂ) ⊗ₜ (1 : ℂ))
    simp at h1
  · apply TensorProduct.ext'
    intro x y
    simp [Representation.tprod_apply]

end Coelestis.Symmetry.Test.DirectProductRule
