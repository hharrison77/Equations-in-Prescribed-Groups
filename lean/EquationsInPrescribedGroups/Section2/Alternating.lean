import EquationsInPrescribedGroups.Section2.Cyclic

/-!
# The alternating group `A₄` (§2)

Noether: "the alternating group passes into the cyclic group of the three basis functions
`φ₂, φ₃, φ₄`." Indeed, the 3-cycle `g = (012)` maps `u ↦ −w`, `v ↦ u`, `w ↦ −v`, hence permutes
`p₀ = vw/u, p₁ = wu/v, p₂ = uv/w` cyclically (`p₀ ↦ p₂ ↦ p₁ ↦ p₀`), while the four-group fixes
them. Applying Abel's cyclic basis (`cyclic_cubic`) to the `pᵢ`, with
`zᵢ = 2pᵢ − p_{i+1} − p_{i+2}`, we get the rational minimal basis

  `σ₁, p₀ + p₁ + p₂, z₀z₁z₂/(z₀z₁ + z₁z₂ + z₂z₀), z₁/z₀ + z₂/z₁ + z₀/z₂`

for `A₄` (characteristic `0`). Degree bound: `[K(x) : E(z₁/z₀)] ≤ 4` by the four-group bound and
`[E(z₁/z₀) : E] ≤ 3` by the cyclic cubic, so `[K(x) : E] ≤ 12 = |A₄|`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open scoped IntermediateField

namespace Noether

namespace Alternating

open KleinFour

variable {K : Type*} [Field K]

/-- The 3-cycle `g = (012)`. -/
def g : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem g_apply : ∀ i, g i = ![1, 2, 0, 3] i := by decide

/-- The elements of `A₄ = V ∪ gV ∪ g²V`. -/
def elems : Finset (Equiv.Perm (Fin 4)) :=
  {1, a, b, c, g, g * a, g * b, g * c, g * g, g * g * a, g * g * b, g * g * c}

/-- **The alternating group** `A₄ = V ∪ gV ∪ g²V ≤ S₄`. -/
def A₄ : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := elems
  mul_mem' {x y} hx hy := by
    have key : ∀ x ∈ elems, ∀ y ∈ elems, x * y ∈ elems := by decide
    exact key x hx y hy
  one_mem' := by simp [elems]
  inv_mem' {x} hx := by
    have key : ∀ x ∈ elems, x⁻¹ ∈ elems := by decide
    exact key x hx

theorem mem_A₄ {π : Equiv.Perm (Fin 4)} :
    π ∈ A₄ ↔ π = 1 ∨ π = a ∨ π = b ∨ π = c ∨ π = g ∨ π = g * a ∨ π = g * b ∨ π = g * c ∨
      π = g * g ∨ π = g * g * a ∨ π = g * g * b ∨ π = g * g * c := by
  change π ∈ (elems : Set _) ↔ _
  simp [elems]

theorem card_A₄ : Nat.card A₄ = 12 := by
  change Nat.card ((elems : Set (Equiv.Perm (Fin 4)))) = 12
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-- `A₄` is the alternating group. -/
theorem A₄_eq_alternatingGroup : A₄ = alternatingGroup (Fin 4) := by
  ext π
  rw [Equiv.Perm.mem_alternatingGroup]
  change π ∈ elems ↔ _
  revert π
  decide

theorem V_le_A₄ : V ≤ A₄ := by
  intro π hπ
  rcases mem_V.1 hπ with rfl | rfl | rfl | rfl <;> simp [mem_A₄]

theorem smul_u_g : g • (u : FunField K 4) = -w := by
  rw [u, w, FunField.smul_algebraMap, ← map_neg]; congr 1; simp [uP, wP, g_apply]; ring
theorem smul_v_g : g • (v : FunField K 4) = u := by
  rw [u, v, FunField.smul_algebraMap]; congr 1; simp [uP, vP, g_apply]; ring
theorem smul_w_g : g • (w : FunField K 4) = -v := by
  rw [v, w, FunField.smul_algebraMap, ← map_neg]; congr 1; simp [vP, wP, g_apply]; ring

/-- `p₀ = vw/u` (Noether's `φ₂`). -/
def p₀ : FunField K 4 := v * w / u
/-- `p₁ = wu/v` (Noether's `φ₃`). -/
def p₁ : FunField K 4 := w * u / v
/-- `p₂ = uv/w` (Noether's `φ₄`). -/
def p₂ : FunField K 4 := u * v / w

/-- `z₀ = 2p₀ − p₁ − p₂`. -/
def z₀ : FunField K 4 := p₀ + p₀ - p₁ - p₂
/-- `z₁ = 2p₁ − p₂ − p₀`. -/
def z₁ : FunField K 4 := p₁ + p₁ - p₂ - p₀
/-- `z₂ = 2p₂ − p₀ − p₁`. -/
def z₂ : FunField K 4 := p₂ + p₂ - p₀ - p₁

/-- **The rational minimal basis for `A₄`.** -/
def basis : Fin 4 → FunField K 4 :=
  ![s₁, p₀ + p₁ + p₂, z₀ * z₁ * z₂ / (z₀ * z₁ + z₁ * z₂ + z₂ * z₀), z₁ / z₀ + z₂ / z₁ + z₀ / z₂]

/-- **`A₄` permutes `φ₂, φ₃, φ₄` cyclically**: `g` maps `p₀ ↦ p₂ ↦ p₁ ↦ p₀`. -/
theorem smul_p_g : g • (p₀ : FunField K 4) = p₂ ∧ g • (p₁ : FunField K 4) = p₀ ∧
    g • (p₂ : FunField K 4) = p₁ := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [p₀, p₁, p₂, smul_div₀', smul_mul', smul_u_g, smul_v_g, smul_w_g] <;> ring

theorem smul_p_a : a • (p₀ : FunField K 4) = p₀ ∧ a • (p₁ : FunField K 4) = p₁ ∧
    a • (p₂ : FunField K 4) = p₂ := by
  have h : a ∈ V := mem_V.2 (by simp)
  exact ⟨(mem_genusField.1 (KleinFour.basis_mem_genusField 1)) a h,
    (mem_genusField.1 (KleinFour.basis_mem_genusField 2)) a h,
    (mem_genusField.1 (KleinFour.basis_mem_genusField 3)) a h⟩

theorem smul_p_b : b • (p₀ : FunField K 4) = p₀ ∧ b • (p₁ : FunField K 4) = p₁ ∧
    b • (p₂ : FunField K 4) = p₂ := by
  have h : b ∈ V := mem_V.2 (by simp)
  exact ⟨(mem_genusField.1 (KleinFour.basis_mem_genusField 1)) b h,
    (mem_genusField.1 (KleinFour.basis_mem_genusField 2)) b h,
    (mem_genusField.1 (KleinFour.basis_mem_genusField 3)) b h⟩

theorem smul_p_c : c • (p₀ : FunField K 4) = p₀ ∧ c • (p₁ : FunField K 4) = p₁ ∧
    c • (p₂ : FunField K 4) = p₂ := by
  have h : c ∈ V := mem_V.2 (by simp)
  exact ⟨(mem_genusField.1 (KleinFour.basis_mem_genusField 1)) c h,
    (mem_genusField.1 (KleinFour.basis_mem_genusField 2)) c h,
    (mem_genusField.1 (KleinFour.basis_mem_genusField 3)) c h⟩

theorem smul_z₀_g : g • (z₀ : FunField K 4) = z₂ := by
  simp only [z₀, z₂, smul_add, smul_sub, smul_p_g.1, smul_p_g.2.1, smul_p_g.2.2]
theorem smul_z₁_g : g • (z₁ : FunField K 4) = z₀ := by
  simp only [z₀, z₁, smul_add, smul_sub, smul_p_g.1, smul_p_g.2.1, smul_p_g.2.2]
theorem smul_z₂_g : g • (z₂ : FunField K 4) = z₁ := by
  simp only [z₁, z₂, smul_add, smul_sub, smul_p_g.1, smul_p_g.2.1, smul_p_g.2.2]

theorem smul_z₀_a : a • (z₀ : FunField K 4) = z₀ := by
  simp only [z₀, smul_add, smul_sub, smul_p_a.1, smul_p_a.2.1, smul_p_a.2.2]
theorem smul_z₁_a : a • (z₁ : FunField K 4) = z₁ := by
  simp only [z₁, smul_add, smul_sub, smul_p_a.1, smul_p_a.2.1, smul_p_a.2.2]
theorem smul_z₂_a : a • (z₂ : FunField K 4) = z₂ := by
  simp only [z₂, smul_add, smul_sub, smul_p_a.1, smul_p_a.2.1, smul_p_a.2.2]
theorem smul_z₀_b : b • (z₀ : FunField K 4) = z₀ := by
  simp only [z₀, smul_add, smul_sub, smul_p_b.1, smul_p_b.2.1, smul_p_b.2.2]
theorem smul_z₁_b : b • (z₁ : FunField K 4) = z₁ := by
  simp only [z₁, smul_add, smul_sub, smul_p_b.1, smul_p_b.2.1, smul_p_b.2.2]
theorem smul_z₂_b : b • (z₂ : FunField K 4) = z₂ := by
  simp only [z₂, smul_add, smul_sub, smul_p_b.1, smul_p_b.2.1, smul_p_b.2.2]
theorem smul_z₀_c : c • (z₀ : FunField K 4) = z₀ := by
  simp only [z₀, smul_add, smul_sub, smul_p_c.1, smul_p_c.2.1, smul_p_c.2.2]
theorem smul_z₁_c : c • (z₁ : FunField K 4) = z₁ := by
  simp only [z₁, smul_add, smul_sub, smul_p_c.1, smul_p_c.2.1, smul_p_c.2.2]
theorem smul_z₂_c : c • (z₂ : FunField K 4) = z₂ := by
  simp only [z₂, smul_add, smul_sub, smul_p_c.1, smul_p_c.2.1, smul_p_c.2.2]

theorem basis_mem_genusField (i : Fin 4) : basis i ∈ genusField (K := K) A₄ := by
  rw [mem_genusField]
  intro π hπ
  have key : π • (p₀ + p₁ + p₂ : FunField K 4) = p₀ + p₁ + p₂ ∧
      π • (z₀ * z₁ * z₂ / (z₀ * z₁ + z₁ * z₂ + z₂ * z₀) : FunField K 4) =
        z₀ * z₁ * z₂ / (z₀ * z₁ + z₁ * z₂ + z₂ * z₀) ∧
      π • (z₁ / z₀ + z₂ / z₁ + z₀ / z₂ : FunField K 4) = z₁ / z₀ + z₂ / z₁ + z₀ / z₂ := by
    rcases mem_A₄.1 hπ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    all_goals
      refine ⟨?_, ?_, ?_⟩ <;>
      simp only [mul_smul, smul_div₀', smul_mul', smul_add, smul_p_a.1, smul_p_a.2.1,
        smul_p_a.2.2, smul_p_b.1, smul_p_b.2.1, smul_p_b.2.2, smul_p_c.1, smul_p_c.2.1,
        smul_p_c.2.2, smul_p_g.1, smul_p_g.2.1, smul_p_g.2.2, smul_z₀_a, smul_z₁_a, smul_z₂_a, smul_z₀_b, smul_z₁_b, smul_z₂_b, smul_z₀_c, smul_z₁_c, smul_z₂_c, smul_z₀_g, smul_z₁_g, smul_z₂_g] <;>
      ring
  fin_cases i
  exacts [smul_s₁ π, key.1, key.2.1, key.2.2]

section CharZero

variable [CharZero K]

/-- The point `x = (3/2, −1, −1/2, 0)`, where `u = 1, v = 2, w = 3`. -/
def pt : Fin 4 → K := ![3 / 2, -1, -1 / 2, 0]

theorem ne_zero_of_eval_pt {p : MvPolynomial (Fin 4) K} (h : MvPolynomial.eval pt p ≠ 0) :
    (algebraMap _ (FunField K 4) p) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ FunField.algebraMap_injective]
  rintro rfl
  simp at h

/-- The numerators `Zᵢ = zᵢ · uvw`, as polynomials. -/
def Z₀P : MvPolynomial (Fin 4) K := 2 * vP ^ 2 * wP ^ 2 - wP ^ 2 * uP ^ 2 - uP ^ 2 * vP ^ 2
/-- The numerators `Zᵢ = zᵢ · uvw`, as polynomials. -/
def Z₁P : MvPolynomial (Fin 4) K := 2 * wP ^ 2 * uP ^ 2 - uP ^ 2 * vP ^ 2 - vP ^ 2 * wP ^ 2
/-- The numerators `Zᵢ = zᵢ · uvw`, as polynomials. -/
def Z₂P : MvPolynomial (Fin 4) K := 2 * uP ^ 2 * vP ^ 2 - vP ^ 2 * wP ^ 2 - wP ^ 2 * uP ^ 2

theorem eval_uvw : MvPolynomial.eval (pt (K := K)) uP = 1 ∧ MvPolynomial.eval (pt (K := K)) vP = 2 ∧
    MvPolynomial.eval (pt (K := K)) wP = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [pt, uP, vP, wP] <;> norm_num

theorem z_mul : z₀ * (u * v * w) = algebraMap _ (FunField K 4) (Z₀P (K := K)) ∧
    z₁ * (u * v * w) = algebraMap _ (FunField K 4) (Z₁P (K := K)) ∧
    z₂ * (u * v * w) = algebraMap _ (FunField K 4) (Z₂P (K := K)) := by
  have hu := u_ne_zero (K := K)
  have hv := v_ne_zero (K := K)
  have hw := w_ne_zero (K := K)
  have hU : algebraMap _ (FunField K 4) (uP (K := K)) = u := rfl
  have hV : algebraMap _ (FunField K 4) (vP (K := K)) = v := rfl
  have hW : algebraMap _ (FunField K 4) (wP (K := K)) = w := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [Z₀P, Z₁P, Z₂P, map_sub, map_mul, map_pow, map_ofNat, hU, hV, hW, z₀, z₁, z₂,
    p₀, p₁, p₂] <;>
  field_simp <;> ring

theorem uvw_ne_zero : (u * v * w : FunField K 4) ≠ 0 :=
  mul_ne_zero (mul_ne_zero u_ne_zero v_ne_zero) w_ne_zero

theorem z₀_ne_zero : (z₀ : FunField K 4) ≠ 0 := fun h => by
  have := z_mul (K := K) |>.1
  rw [h, zero_mul] at this
  exact ne_zero_of_eval_pt (by
    obtain ⟨h1, h2, h3⟩ := eval_uvw (K := K)
    simp [Z₀P, h1, h2, h3]; norm_num) this.symm
theorem z₁_ne_zero : (z₁ : FunField K 4) ≠ 0 := fun h => by
  have := z_mul (K := K) |>.2.1
  rw [h, zero_mul] at this
  exact ne_zero_of_eval_pt (by
    obtain ⟨h1, h2, h3⟩ := eval_uvw (K := K)
    simp [Z₁P, h1, h2, h3]; norm_num) this.symm
theorem z₂_ne_zero : (z₂ : FunField K 4) ≠ 0 := fun h => by
  have := z_mul (K := K) |>.2.2
  rw [h, zero_mul] at this
  exact ne_zero_of_eval_pt (by
    obtain ⟨h1, h2, h3⟩ := eval_uvw (K := K)
    simp [Z₂P, h1, h2, h3]; norm_num) this.symm

theorem τ₂_ne_zero : (z₀ * z₁ + z₁ * z₂ + z₂ * z₀ : FunField K 4) ≠ 0 := fun h => by
  obtain ⟨e0, e1, e2⟩ := z_mul (K := K)
  have : algebraMap _ (FunField K 4)
      (Z₀P * Z₁P + Z₁P * Z₂P + Z₂P * Z₀P : MvPolynomial (Fin 4) K) = 0 := by
    rw [map_add, map_add, map_mul, map_mul, map_mul, ← e0, ← e1, ← e2]
    linear_combination (u * v * w) ^ 2 * h
  exact ne_zero_of_eval_pt (by
    obtain ⟨h1, h2, h3⟩ := eval_uvw (K := K)
    simp [Z₀P, Z₁P, Z₂P, h1, h2, h3]; norm_num) this

theorem sum_z : (z₀ + z₁ + z₂ : FunField K 4) = 0 := by
  simp only [z₀, z₁, z₂]; ring

/-- **`A₄` has a rational minimal basis** (characteristic `0`):
`σ₁, p₀ + p₁ + p₂, z₀z₁z₂/(z₀z₁ + z₁z₂ + z₂z₀), z₁/z₀ + z₂/z₁ + z₀/z₂`. -/
theorem isMinimalBasis : IsMinimalBasis A₄ (basis (K := K)) := by
  set E := IntermediateField.adjoin K (Set.range (basis (K := K)))
  have hmem : ∀ i, basis (K := K) i ∈ E := fun i => IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
  obtain ⟨hint, hfin, hm₀, hm₁, hm₂⟩ := cyclic_cubic (F := E) (z₀ := z₀) (z₁ := z₁) (z₂ := z₂)
    sum_z z₀_ne_zero z₁_ne_zero z₂_ne_zero τ₂_ne_zero ⟨_, hmem 2⟩ ⟨_, hmem 3⟩
    (by rw [IntermediateField.algebraMap_apply]; simp [basis])
    (by rw [IntermediateField.algebraMap_apply]; simp [basis])
  set E₁ := E⟮(z₁ / z₀ : FunField K 4)⟯
  have hin : ∀ y ∈ E₁, ∃ f : E₁, algebraMap E₁ (FunField K 4) f = y := fun y hy => ⟨⟨y, hy⟩, rfl⟩
  have hEin : ∀ e : E, (e : FunField K 4) ∈ E₁ := fun e => E₁.algebraMap_mem e
  have h3 : (3 : FunField K 4) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (FunField K 4)) 3, Ne,
      map_eq_zero_iff _ (algebraMap K (FunField K 4)).injective]
    exact three_ne_zero
  have hS : p₀ + p₁ + p₂ ∈ E₁ := by
    have := hEin ⟨_, hmem 1⟩
    simpa [basis] using this
  have h3E : (3 : FunField K 4) ∈ E₁ := by
    rw [← map_ofNat (algebraMap K (FunField K 4)) 3]
    exact hEin ⟨_, E.algebraMap_mem 3⟩
  have hp : ∀ (p z : FunField K 4), z ∈ E₁ → p = (p₀ + p₁ + p₂ + z) / 3 → p ∈ E₁ :=
    fun p z hz hp => hp ▸ div_mem (add_mem hS hz) h3E
  have hp₀ : p₀ ∈ E₁ := hp _ _ hm₀ (by rw [eq_div_iff h3]; simp only [z₀]; ring)
  have hp₁ : p₁ ∈ E₁ := hp _ _ hm₁ (by rw [eq_div_iff h3]; simp only [z₁]; ring)
  have hp₂ : p₂ ∈ E₁ := hp _ _ hm₂ (by rw [eq_div_iff h3]; simp only [z₂]; ring)
  obtain ⟨hfd₂, hfin₂⟩ := finrank_le_four (F := E₁) (two_ne_zero (α := K))
    (fun k => hin _ (hEin ⟨_, E.algebraMap_mem k⟩)) (by
      intro i
      apply hin
      fin_cases i
      · have h0 : KleinFour.basis (K := K) 0 = Alternating.basis 0 := by
          simp [Alternating.basis, KleinFour.basis]
        change KleinFour.basis (K := K) 0 ∈ E₁
        rw [h0]; exact hEin ⟨_, hmem 0⟩
      · have e : KleinFour.basis (K := K) 1 = p₀ := by simp [KleinFour.basis, p₀]
        change KleinFour.basis (K := K) 1 ∈ E₁
        rw [e]; exact hp₀
      · have e : KleinFour.basis (K := K) 2 = p₁ := by simp [KleinFour.basis, p₁]
        change KleinFour.basis (K := K) 2 ∈ E₁
        rw [e]; exact hp₁
      · have e : KleinFour.basis (K := K) 3 = p₂ := by simp [KleinFour.basis, p₂]
        change KleinFour.basis (K := K) 3 ∈ E₁
        rw [e]; exact hp₂)
  have hfd₁ : FiniteDimensional E E₁ := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional E (FunField K 4) := FiniteDimensional.trans E E₁ _
  have : Module.Free E E₁ := Module.Free.of_divisionRing _ _
  have : Module.Free E₁ (FunField K 4) := Module.Free.of_divisionRing _ _
  refine IsMinimalBasis.of_finrank_le basis_mem_genusField ?_
  rw [card_A₄, ← Module.finrank_mul_finrank E E₁ (FunField K 4)]
  calc Module.finrank E E₁ * Module.finrank E₁ (FunField K 4) ≤ 3 * 4 :=
        Nat.mul_le_mul hfin hfin₂
    _ = 12 := rfl

end CharZero

end Alternating

end Noether
