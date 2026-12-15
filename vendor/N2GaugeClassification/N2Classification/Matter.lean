import N2Classification.RootData

/-!
# Hypermultiplet content and the conformality condition

A hypermultiplet of a theory with simple gauge algebra `𝔤` is an irreducible
representation `R_λ` (Dynkin labels `λ`) carried either by a **full** hypermultiplet
(fields in `R ⊕ R̄`) or, when `R` is pseudoreal, by a **half** hypermultiplet.

With the Dynkin index normalised so that `ℓ(adj) = 2h^∨`, the one-loop β-function
coefficient is
  `b = 2h^∨ - ∑_full ℓ(R) - ½ ∑_half ℓ(R)`,
and the theory is conformal iff `b = 0`, i.e.
  `2 ∑_full ℓ(R) + ∑_half ℓ(R) = 2 ℓ(adj)`.
Since `ind = (positive constant) • ℓ`, we state it with `ind` (no division anywhere).

For `b = 0` the Witten anomaly of `USp(2n)` vanishes automatically (it is the parity of
the number of half-hypers weighted by `ℓ`, i.e. of `2b`), so no anomaly condition is imposed.

Trivial representations (free decoupled hypers) are excluded.

## Normal form

A full hyper in `R` is the same as a full hyper in `R̄`, and a full hyper in a pseudoreal
`R` is two half-hypers.  So a matter content is determined by its **multiplicity function**:
for each canonical representative `u = min_lex(λ, -w₀λ)` count full hypers, or half-hypers
when `u` is pseudoreal (`mult`).
-/

namespace N2

structure Hyper where
  /-- Dynkin labels of the highest weight. -/
  w : List Nat
  /-- `true` for a half-hypermultiplet. -/
  half : Bool
deriving Repr, DecidableEq

def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x < y || (x == y && lexLe xs ys)

namespace SimpleData

variable (g : SimpleData)

def zeroW : List Nat := List.replicate g.rank 0

/-- A legitimate hypermultiplet: right number of labels, non-trivial, and half-hypers only
in pseudoreal representations. -/
def HyperValid (h : Hyper) : Prop :=
  h.w.length = g.rank ∧ h.w ≠ g.zeroW ∧ (h.half = true → g.pseudoreal h.w = true)

/-- Contribution to `2(2h^∨ - b)` (in units of `ind`). -/
def contrib (h : Hyper) : Nat := if h.half then g.ind h.w else 2 * g.ind h.w

/-- The total gauge-side quantity `2 · ind(adj)` (`= 4h^∨` in units of `ℓ`). -/
def target : Nat := 2 * g.ind g.adjoint

/-- **Conformality**: the one-loop β-function vanishes. -/
def Conformal (c : List Hyper) : Prop := lsum (c.map g.contrib) = g.target

/-- Canonical representative of `{λ, -w₀λ}`. -/
def canon (w : List Nat) : List Nat := if lexLe w (g.dual w) then w else g.dual w

/-- Number of counting units carried by a hyper (half-hypers for pseudoreal reps,
full hypers otherwise). -/
def units (h : Hyper) : Nat := if h.half then 1 else if g.pseudoreal h.w then 2 else 1

/-- Weight of one counting unit of the canonical representation `u`. -/
def wt (u : List Nat) : Nat := if g.pseudoreal u then g.ind u else 2 * g.ind u

/-- Multiplicity of the canonical representation `u` in the content `c`. -/
def mult (c : List Hyper) (u : List Nat) : Nat :=
  lsum (c.map fun h => if g.canon h.w = u then g.units h else 0)

end SimpleData

/-! ## Certificates -/

/-- The finite data from which the classification for a fixed `𝔤` is read off. -/
structure Certificate where
  /-- Box bounds: every non-admissible weight dominates some `Kᵢ eᵢ`. -/
  K : List Nat
  /-- All non-trivial irreps that fit in a conformal theory: `2ℓ ≤ 4h^∨`, or `ℓ ≤ 4h^∨` if
  pseudoreal (a single half-hyper). -/
  irreps : List (List Nat)
  /-- Their canonical representatives (one per pair `{R, R̄}`), in a fixed order. -/
  adm : List (List Nat)
  /-- All solutions: multiplicity vectors aligned with `adm`. -/
  sols : List (List Nat)
  /-- Literal value of `target` (checked), so the kernel computes it only once. -/
  T : Nat
  /-- Literal values of the unit weights `wt` on `adm` (checked). -/
  Wl : List Nat

namespace Certificate

variable (g : SimpleData) (C : Certificate)

def W : List Nat := C.adm.map g.wt

/-- The check, parametrised by the values `T` of `target` and `W` of the unit weights. -/
def checkCore (T : Nat) (W : List Nat) : Bool :=
  C.K.length == g.rank &&
  (cuts C.K).all (fun e => T < g.ind e) &&
  (box C.K).all (fun w =>
    w == g.zeroW || T < g.ind w || T < g.wt w ||
      (C.irreps.contains w && C.adm.contains (g.canon w) &&
        g.ind (g.canon w) == g.ind w &&
        g.pseudoreal (g.canon w) == g.pseudoreal w)) &&
  C.irreps.all (fun w => g.wt w ≤ T && w.length == g.rank && w != g.zeroW) &&
  W.all (fun x => 0 < x) &&
  decide C.adm.Nodup &&
  (box (W.map fun x => T / x + 1)).all (fun m => (dot m W == T) == C.sols.contains m) &&
  C.sols.all (fun m => dot m W == T)

/-- The specification: `checkCore` at the true values. -/
def checkSpec : Bool := C.checkCore g g.target (C.W g)

/-- The Boolean certificate check, to be run by `decide +kernel`. -/
def check : Bool := C.checkCore g C.T C.Wl && C.Wl == C.W g && C.T == g.target

theorem checkSpec_of_check (h : C.check g = true) : C.checkSpec g = true := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [checkSpec, ← h2, ← h3]; exact h1

end Certificate

/-! ## Soundness of certificates -/

section Soundness

variable {g : SimpleData} {C : Certificate}

private theorem lsum_le_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ lsum l
  | _ :: xs, _, .head _ => Nat.le_add_right _ _
  | y :: xs, _, .tail _ h => Nat.le_trans (lsum_le_of_mem h) (Nat.le_add_left _ y)

private theorem wt_le_contrib (h : Hyper) (hv : g.HyperValid h) : g.wt h.w ≤ g.contrib h := by
  obtain ⟨_, _, hh⟩ := hv
  unfold SimpleData.contrib SimpleData.wt
  cases hp : g.pseudoreal h.w <;> cases hhalf : h.half <;> simp_all <;> omega

/-- The facts the box check provides about an admissible weight. -/
private theorem admissible_facts (hC : C.checkSpec g = true) (w : List Nat)
    (hlen : w.length = g.rank) (hne : w ≠ g.zeroW) (hle : g.wt w ≤ g.target) :
    w ∈ C.irreps ∧ g.canon w ∈ C.adm ∧ g.ind (g.canon w) = g.ind w ∧
      g.pseudoreal (g.canon w) = g.pseudoreal w := by
  simp only [Certificate.checkSpec, Certificate.checkCore, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨⟨⟨⟨⟨hK, hcut⟩, hbox⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hC
  rcases box_or_cut w C.K (by rw [hlen, hK]) with hb | ⟨e, he, hew⟩
  · have := hbox w (mem_box hb)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true,
      List.contains_iff_mem] at this
    rcases this with ((h | h) | h) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    · exact absurd h hne
    · have : g.ind w ≤ g.wt w := by unfold SimpleData.wt; split <;> omega
      omega
    · omega
    · exact ⟨h0, h1, h2, h3⟩
  · have h1 := hcut e he
    have h2 := g.ind_mono hew
    have h3 : g.ind w ≤ g.wt w := by unfold SimpleData.wt; split <;> omega
    try simp only [decide_eq_true_eq] at h1
    omega

private theorem contrib_eq (w : List Nat) (half : Bool)
    (hv : half = true → g.pseudoreal w = true)
    (h2 : g.ind (g.canon w) = g.ind w) (h3 : g.pseudoreal (g.canon w) = g.pseudoreal w) :
    g.contrib ⟨w, half⟩ = g.units ⟨w, half⟩ * g.wt (g.canon w) := by
  unfold SimpleData.contrib SimpleData.units SimpleData.wt
  rw [h2, h3]
  cases half <;> cases hp : g.pseudoreal w <;> simp_all

/-- `∑_{u ∈ adm} f u · wt u`. -/
private def S (g : SimpleData) (adm : List (List Nat)) (f : List Nat → Nat) : Nat :=
  lsum (adm.map fun u => f u * g.wt u)

private theorem S_add (adm : List (List Nat)) (f f' : List Nat → Nat) :
    S g adm (fun u => f u + f' u) = S g adm f + S g adm f' := by
  induction adm with
  | nil => rfl
  | cons u us ih =>
      simp only [S, List.map, lsum] at ih ⊢
      rw [ih, Nat.add_mul]; omega

private theorem S_single (v : List Nat) (k : Nat) :
    ∀ adm : List (List Nat), adm.Nodup → v ∈ adm →
      S g adm (fun u => if v = u then k else 0) = k * g.wt v
  | [], _, h => by simp at h
  | u :: us, hnd, hmem => by
      simp only [S, List.map, lsum]
      rw [List.nodup_cons] at hnd
      by_cases hvu : v = u
      · subst hvu
        have : S g us (fun u => if v = u then k else 0) = 0 := by
          have hz : ∀ l : List (List Nat), v ∉ l →
              S g l (fun u => if v = u then k else 0) = 0 := by
            intro l hl
            induction l with
            | nil => rfl
            | cons x xs ih =>
                simp only [S, List.map, lsum] at ih ⊢
                have hvx : v ≠ x := fun h => hl (h ▸ List.mem_cons_self)
                rw [if_neg hvx, ih (fun h => hl (List.mem_cons_of_mem _ h))]
                simp
          exact hz us hnd.1
        simp only [S] at this
        simp [this]
      · have hm : v ∈ us := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h hvu
          · exact h
        have := S_single v k us hnd.2 hm
        simp only [S] at this
        simp [hvu, this]

private theorem S_zero (adm : List (List Nat)) : S g adm (fun _ => 0) = 0 := by
  induction adm with
  | nil => rfl
  | cons u us ih => simp only [S, List.map, lsum, Nat.zero_mul] at ih ⊢; simpa using ih

/-- The key bookkeeping identity: total contribution = `∑_u mult(u) · wt(u)`. -/
private theorem lsum_contrib (hC : C.checkSpec g = true) :
    ∀ c : List Hyper, (∀ h ∈ c, g.HyperValid h) →
      (∀ h ∈ c, g.wt h.w ≤ g.target) →
      lsum (c.map g.contrib) = S g C.adm (g.mult c)
  | [], _, _ => by
      simp only [List.map, lsum]
      have : (g.mult []) = fun _ => 0 := by funext u; rfl
      rw [this, S_zero]
  | h :: c, hv, hb => by
      have hnd : C.adm.Nodup := by
        simp only [Certificate.checkSpec, Certificate.checkCore, Bool.and_eq_true,
          decide_eq_true_eq] at hC
        exact hC.1.1.2
      obtain ⟨hlen, hne, hhalf⟩ := hv h List.mem_cons_self
      obtain ⟨_, h1, h2, h3⟩ := admissible_facts hC h.w hlen hne (hb h List.mem_cons_self)
      have hm : g.mult (h :: c) =
          fun u => (if g.canon h.w = u then g.units h else 0) + g.mult c u := by
        funext u; rfl
      simp only [List.map, lsum]
      rw [hm, S_add, S_single _ _ _ hnd h1,
        lsum_contrib hC c (fun x hx => hv x (List.mem_cons_of_mem _ hx))
          (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
      have := contrib_eq (g := g) h.w h.half hhalf h2 h3
      cases h; simp_all

private theorem S_eq_dot (f : List Nat → Nat) :
    ∀ adm : List (List Nat), S g adm f = dot (adm.map f) (adm.map g.wt)
  | [] => rfl
  | u :: us => by
      have := S_eq_dot f us
      simp only [S, List.map, lsum, dot] at this ⊢
      rw [this]

private theorem term_le_S (f : List Nat → Nat) :
    ∀ adm : List (List Nat), ∀ u ∈ adm, f u * g.wt u ≤ S g adm f
  | [], _, h => by simp at h
  | v :: vs, u, hu => by
      simp only [S, List.map, lsum]
      rcases List.mem_cons.mp hu with rfl | h
      · omega
      · have := term_le_S f vs u h; simp only [S] at this; omega

private theorem ltP_of_forall (f b : List Nat → Nat) :
    ∀ adm : List (List Nat), (∀ u ∈ adm, f u < b u) → LtP (adm.map f) (adm.map b)
  | [], _ => .nil
  | u :: us, h => .cons (h u List.mem_cons_self)
      (ltP_of_forall f b us (fun v hv => h v (List.mem_cons_of_mem _ hv)))

/-- **Soundness of certificates.**  If the certificate checks, then a list of valid
hypermultiplets is conformal iff every hyper is in one of the admissible irreps and the
multiplicity vector is one of the listed solutions. -/
theorem Certificate.classify (hC : C.check g = true) (c : List Hyper)
    (hv : ∀ h ∈ c, g.HyperValid h) :
    g.Conformal c ↔
      (∀ h ∈ c, h.w ∈ C.irreps) ∧ C.adm.map (g.mult c) ∈ C.sols := by
  replace hC := C.checkSpec_of_check g hC
  have hC' := hC
  simp only [Certificate.checkSpec, Certificate.checkCore, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hC'
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hirr⟩, hpos⟩, _⟩, hsol⟩, hsols⟩ := hC'
  constructor
  · intro hconf
    have hb : ∀ h ∈ c, g.wt h.w ≤ g.target := by
      intro h hh
      have := lsum_le_of_mem (List.mem_map_of_mem (f := g.contrib) hh)
      unfold SimpleData.Conformal at hconf
      exact Nat.le_trans (wt_le_contrib h (hv h hh)) (hconf ▸ this)
    have hadm : ∀ h ∈ c, h.w ∈ C.irreps := fun h hh =>
      (admissible_facts hC h.w (hv h hh).1 (hv h hh).2.1 (hb h hh)).1
    refine ⟨hadm, ?_⟩
    have hS := lsum_contrib hC c hv hb
    unfold SimpleData.Conformal at hconf
    rw [hconf] at hS
    -- the multiplicity vector lies in the box
    have hbox : C.adm.map (g.mult c) ∈
        box ((C.W g).map fun x => g.target / x + 1) := by
      apply mem_box
      simp only [Certificate.W, List.map_map]
      apply ltP_of_forall
      intro u hu
      have h1 := term_le_S (g := g) (g.mult c) C.adm u hu
      have h2 := hpos (g.wt u) (List.mem_map_of_mem hu)
      rw [← hS] at h1
      have : g.mult c u ≤ g.target / g.wt u := (Nat.le_div_iff_mul_le h2).mpr h1
      show g.mult c u < g.target / g.wt u + 1
      omega
    have := hsol _ hbox
    rw [S_eq_dot] at hS
    simp only [Certificate.W] at this
    rw [← hS] at this
    simpa using this
  · rintro ⟨hadm, hm⟩
    have hb : ∀ h ∈ c, g.wt h.w ≤ g.target := by
      intro h hh
      have := hirr _ (hadm h hh)
      try simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.1
    have hS := lsum_contrib hC c hv hb
    unfold SimpleData.Conformal
    rw [hS, S_eq_dot]
    exact hsols _ hm
end Soundness

end N2
