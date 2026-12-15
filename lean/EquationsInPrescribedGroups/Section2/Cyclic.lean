import EquationsInPrescribedGroups.Section2.KleinFour

/-!
# The cyclic group of order three (§2)

Noether: "For the cyclic group, however, a rational-number basis is already known from Abel,
although not formulated as such."

For three quantities `z₀, z₁, z₂` with `z₀ + z₁ + z₂ = 0` (e.g. `zᵢ = 3xᵢ − σ₁`), the cyclic
group permuting them has the invariants

  `a = z₀z₁z₂ / (z₀z₁ + z₁z₂ + z₂z₀)`   (Noether's `φ₂ = τ₃/τ₂`),
  `b = z₁/z₀ + z₂/z₁ + z₀/z₂`,

and `t = z₁/z₀` satisfies the cubic `t³ − b t² − (b + 3) t − 1 = 0` (the Möbius map
`t ↦ −(1 + t)/t` of order three permutes its roots), while
`z₀ = a (t² + t + 1)/(t (1 + t))`. So the `zᵢ` lie in an extension of degree `≤ 3` of any field
containing `a` and `b` (`cyclic_cubic`). For `A₃ ≤ S₃` this gives the rational minimal basis
`σ₁, a, b` (`Cyclic.isMinimalBasis`, characteristic `0`); the same lemma handles `A₄`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open scoped Polynomial IntermediateField

namespace Noether

/-- A root of a monic polynomial of degree `d` has degree at most `d`. -/
theorem finrank_adjoin_le_of_monic {F L : Type*} [Field F] [Field L] [Algebra F L] (x : L)
    (P : F[X]) (hP : P.Monic) (hPx : Polynomial.aeval x P = 0) :
    IsIntegral F x ∧ Module.finrank F F⟮x⟯ ≤ P.natDegree := by
  have hint : IsIntegral F x := ⟨P, hP, by rw [← Polynomial.aeval_def]; exact hPx⟩
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F x hP.ne_zero hPx)

/-- **Abel's cyclic cubic.** If `z₀ + z₁ + z₂ = 0`, `z₀z₁z₂ ≠ 0`, `τ₂ = z₀z₁ + z₁z₂ + z₂z₀ ≠ 0`,
and the field `F` contains `a = z₀z₁z₂/τ₂` and `b = z₁/z₀ + z₂/z₁ + z₀/z₂`, then `t = z₁/z₀`
has degree `≤ 3` over `F` and `F(t)` contains `z₀, z₁, z₂`. -/
theorem cyclic_cubic {F L : Type*} [Field F] [Field L] [Algebra F L] {z₀ z₁ z₂ : L}
    (hsum : z₀ + z₁ + z₂ = 0) (h₀ : z₀ ≠ 0) (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0)
    (hτ : z₀ * z₁ + z₁ * z₂ + z₂ * z₀ ≠ 0) (a b : F)
    (ha : algebraMap F L a = z₀ * z₁ * z₂ / (z₀ * z₁ + z₁ * z₂ + z₂ * z₀))
    (hb : algebraMap F L b = z₁ / z₀ + z₂ / z₁ + z₀ / z₂) :
    IsIntegral F (z₁ / z₀) ∧ Module.finrank F F⟮z₁ / z₀⟯ ≤ 3 ∧
      z₀ ∈ F⟮z₁ / z₀⟯ ∧ z₁ ∈ F⟮z₁ / z₀⟯ ∧ z₂ ∈ F⟮z₁ / z₀⟯ := by
  have hz₂ : z₂ = -z₀ - z₁ := by linear_combination hsum
  subst hz₂
  have h01 : z₀ + z₁ ≠ 0 := fun h => h₂ (by linear_combination -h)
  set t := z₁ / z₀
  set P : F[X] := Polynomial.X ^ 3 - Polynomial.C b * Polynomial.X ^ 2 -
    Polynomial.C (b + 3) * Polynomial.X - 1
  have hdeg : P.natDegree = 3 := by simp only [P]; compute_degree!
  have hP : P.Monic := by simp only [P]; monicity!
  have hPt : Polynomial.aeval t P = 0 := by
    simp only [P, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_add,
      map_one, hb, map_ofNat, t]
    field_simp
    ring
  obtain ⟨hint, hfin⟩ := finrank_adjoin_le_of_monic t P hP hPt
  have ht : t ∈ F⟮t⟯ := IntermediateField.mem_adjoin_simple_self F t
  have haF : algebraMap F L a ∈ F⟮t⟯ := IntermediateField.algebraMap_mem _ a
  have hz₀ : z₀ = algebraMap F L a * (t ^ 2 + t + 1) / (t * (1 + t)) := by
    have hq : z₀ ^ 2 + z₀ * z₁ + z₁ ^ 2 ≠ 0 := fun h => hτ (by linear_combination -h)
    have ha' : algebraMap F L a = z₀ * z₁ * (z₀ + z₁) / (z₀ ^ 2 + z₀ * z₁ + z₁ ^ 2) := by
      rw [ha]
      rw [div_eq_div_iff hτ hq]
      ring
    have e1 : t ^ 2 + t + 1 = (z₀ ^ 2 + z₀ * z₁ + z₁ ^ 2) / z₀ ^ 2 := by
      simp only [t]; field_simp; ring
    have e2 : t * (1 + t) = z₁ * (z₀ + z₁) / z₀ ^ 2 := by
      simp only [t]; field_simp
    rw [e1, e2, ha']
    field_simp
    rw [div_self (by convert hq using 1; ring)]
  have hm₀ : z₀ ∈ F⟮t⟯ := by
    rw [hz₀]
    exact div_mem (mul_mem haF (add_mem (add_mem (pow_mem ht 2) ht) (one_mem _)))
      (mul_mem ht (add_mem (one_mem _) ht))
  have hm₁ : z₁ ∈ F⟮t⟯ := by
    have : z₁ = t * z₀ := by simp only [t]; field_simp
    rw [this]; exact mul_mem ht hm₀
  exact ⟨hint, hdeg ▸ hfin, hm₀, hm₁, sub_mem (neg_mem hm₀) hm₁⟩

namespace Cyclic

variable {K : Type*} [Field K]

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
def c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem c_apply : ∀ i, c i = ![1, 2, 0] i := by decide

/-- The elements of `A₃`. -/
def elems : Finset (Equiv.Perm (Fin 3)) := {1, c, c * c}

/-- **The cyclic group** `A₃ = {1, (012), (021)} ≤ S₃`. -/
def A₃ : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := elems
  mul_mem' {x y} hx hy := by
    have key : ∀ x ∈ elems, ∀ y ∈ elems, x * y ∈ elems := by decide
    exact key x hx y hy
  one_mem' := by simp [elems]
  inv_mem' {x} hx := by
    have key : ∀ x ∈ elems, x⁻¹ ∈ elems := by decide
    exact key x hx

theorem mem_A₃ {π : Equiv.Perm (Fin 3)} : π ∈ A₃ ↔ π = 1 ∨ π = c ∨ π = c * c := by
  change π ∈ (elems : Set _) ↔ _
  simp [elems]

theorem card_A₃ : Nat.card A₃ = 3 := by
  change Nat.card ((elems : Set (Equiv.Perm (Fin 3)))) = 3
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-- `A₃` is the alternating group. -/
theorem A₃_eq_alternatingGroup : A₃ = alternatingGroup (Fin 3) := by
  ext π
  rw [Equiv.Perm.mem_alternatingGroup]
  change π ∈ elems ↔ _
  revert π
  decide

/-- `zᵢ = 3xᵢ − σ₁` as polynomials. -/
def z₀P : MvPolynomial (Fin 3) K := 2 * .X 0 - .X 1 - .X 2
/-- `zᵢ = 3xᵢ − σ₁` as polynomials. -/
def z₁P : MvPolynomial (Fin 3) K := 2 * .X 1 - .X 2 - .X 0
/-- `zᵢ = 3xᵢ − σ₁` as polynomials. -/
def z₂P : MvPolynomial (Fin 3) K := 2 * .X 2 - .X 0 - .X 1

/-- `z₀ = 2x₀ − x₁ − x₂`. -/
def z₀ : FunField K 3 := algebraMap _ _ (z₀P (K := K))
/-- `z₁ = 2x₁ − x₂ − x₀`. -/
def z₁ : FunField K 3 := algebraMap _ _ (z₁P (K := K))
/-- `z₂ = 2x₂ − x₀ − x₁`. -/
def z₂ : FunField K 3 := algebraMap _ _ (z₂P (K := K))
/-- `σ₁ = x₀ + x₁ + x₂`. -/
def s₁ : FunField K 3 := FunField.X 0 + FunField.X 1 + FunField.X 2

/-- **The rational minimal basis for `A₃`**: `σ₁`, `φ₂ = τ₃/τ₂` and `z₁/z₀ + z₂/z₁ + z₀/z₂`. -/
def basis : Fin 3 → FunField K 3 :=
  ![s₁, z₀ * z₁ * z₂ / (z₀ * z₁ + z₁ * z₂ + z₂ * z₀), z₁ / z₀ + z₂ / z₁ + z₀ / z₂]

theorem smul_z₀ : c • (z₀ : FunField K 3) = z₁ := by
  rw [z₀, FunField.smul_algebraMap]; congr 1; simp [z₀P, z₁P, c_apply, map_ofNat]
theorem smul_z₁ : c • (z₁ : FunField K 3) = z₂ := by
  rw [z₁, FunField.smul_algebraMap]; congr 1; simp [z₁P, z₂P, c_apply, map_ofNat]
theorem smul_z₂ : c • (z₂ : FunField K 3) = z₀ := by
  rw [z₂, FunField.smul_algebraMap]; congr 1; simp [z₂P, z₀P, c_apply, map_ofNat]

theorem smul_s₁ (π : Equiv.Perm (Fin 3)) : π • (s₁ : FunField K 3) = s₁ := by
  have h : ∀ r : FunField K 3, r = FunField.X 0 + FunField.X 1 + FunField.X 2 → π • r = r := by
    rintro r rfl
    simp only [smul_add, FunField.smul_X]
    have := Equiv.sum_comp π (fun i => (FunField.X i : FunField K 3))
    simpa [Fin.sum_univ_three, add_assoc] using this
  exact h _ rfl

theorem basis_mem_genusField (i : Fin 3) : basis i ∈ genusField (K := K) A₃ := by
  rw [mem_genusField]
  intro π hπ
  have key : π • (z₀ * z₁ * z₂ / (z₀ * z₁ + z₁ * z₂ + z₂ * z₀) : FunField K 3) =
        z₀ * z₁ * z₂ / (z₀ * z₁ + z₁ * z₂ + z₂ * z₀) ∧
      π • (z₁ / z₀ + z₂ / z₁ + z₀ / z₂ : FunField K 3) = z₁ / z₀ + z₂ / z₁ + z₀ / z₂ := by
    rcases mem_A₃.1 hπ with rfl | rfl | rfl
    · simp
    all_goals
      refine ⟨?_, ?_⟩ <;>
      simp only [mul_smul, smul_div₀', smul_mul', smul_add, smul_z₀, smul_z₁, smul_z₂] <;>
      ring
  fin_cases i
  exacts [smul_s₁ π, key.1, key.2]

section CharZero

variable [CharZero K]

theorem ne_zero_of_eval {p : MvPolynomial (Fin 3) K} (h : MvPolynomial.eval ![1, 0, 0] p ≠ 0) :
    (algebraMap _ (FunField K 3) p) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ FunField.algebraMap_injective]
  rintro rfl
  simp at h

theorem z₀_ne_zero : (z₀ : FunField K 3) ≠ 0 := ne_zero_of_eval (by norm_num [z₀P])
theorem z₁_ne_zero : (z₁ : FunField K 3) ≠ 0 := ne_zero_of_eval (by norm_num [z₁P])
theorem z₂_ne_zero : (z₂ : FunField K 3) ≠ 0 := ne_zero_of_eval (by norm_num [z₂P])

theorem τ₂_ne_zero : (z₀ * z₁ + z₁ * z₂ + z₂ * z₀ : FunField K 3) ≠ 0 := by
  have : (z₀ * z₁ + z₁ * z₂ + z₂ * z₀ : FunField K 3) =
      algebraMap _ _ (z₀P * z₁P + z₁P * z₂P + z₂P * z₀P : MvPolynomial (Fin 3) K) := by
    simp [z₀, z₁, z₂]
  rw [this]
  exact ne_zero_of_eval (by norm_num [z₀P, z₁P, z₂P])

theorem sum_z : (z₀ + z₁ + z₂ : FunField K 3) = 0 := by
  simp only [z₀, z₁, z₂, ← map_add]
  rw [map_eq_zero_iff _ FunField.algebraMap_injective]
  simp only [z₀P, z₁P, z₂P]; ring

/-- `3 x₀ = σ₁ + z₀`, etc. -/
theorem X_eq :
    FunField.X 0 = (s₁ + z₀) / (3 : FunField K 3) ∧ FunField.X 1 = (s₁ + z₁) / (3 : FunField K 3) ∧
    FunField.X 2 = (s₁ + z₂) / (3 : FunField K 3) := by
  have h3 : (3 : FunField K 3) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (FunField K 3)) 3, Ne,
      map_eq_zero_iff _ (algebraMap K (FunField K 3)).injective]
    exact three_ne_zero
  simp only [s₁, z₀, z₁, z₂, z₀P, z₁P, z₂P, map_sub, map_mul, map_ofNat, FunField.X]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **`A₃` has a rational minimal basis** (characteristic `0`): `σ₁`, `τ₃/τ₂` and
`z₁/z₀ + z₂/z₁ + z₀/z₂` with `zᵢ = 3xᵢ − σ₁`. -/
theorem isMinimalBasis : IsMinimalBasis A₃ (basis (K := K)) := by
  set E := IntermediateField.adjoin K (Set.range (basis (K := K)))
  have hmem : ∀ i, basis (K := K) i ∈ E := fun i => IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
  obtain ⟨hint, hfin, hm₀, hm₁, hm₂⟩ := cyclic_cubic (F := E) (z₀ := z₀) (z₁ := z₁) (z₂ := z₂)
    sum_z z₀_ne_zero z₁_ne_zero z₂_ne_zero τ₂_ne_zero ⟨_, hmem 1⟩ ⟨_, hmem 2⟩
    (by rw [IntermediateField.algebraMap_apply]; simp [basis])
    (by rw [IntermediateField.algebraMap_apply]; simp [basis])
  set E₁ := E⟮(z₁ / z₀ : FunField K 3)⟯
  have htop : E₁ = ⊤ := by
    apply IntermediateField.toSubfield_injective
    rw [IntermediateField.top_toSubfield]
    have hE : ∀ y ∈ E, y ∈ E₁ := fun y hy => E₁.algebraMap_mem ⟨y, hy⟩
    have hsE : s₁ ∈ E₁ := hE _ (hmem 0)
    have h3E : (3 : FunField K 3) ∈ E₁ := by
      rw [← map_ofNat (algebraMap K (FunField K 3)) 3]
      exact hE _ (E.algebraMap_mem 3)
    refine FunField.subfield_eq_top ?_ ?_
    · rintro _ ⟨k, rfl⟩
      exact hE _ (E.algebraMap_mem k)
    · obtain ⟨h0, h1, h2⟩ := X_eq (K := K)
      intro i
      change FunField.X i ∈ E₁
      fin_cases i
      · rw [show ((⟨0, by omega⟩ : Fin 3)) = 0 from rfl, h0]
        exact div_mem (add_mem hsE hm₀) h3E
      · rw [show ((⟨1, by omega⟩ : Fin 3)) = 1 from rfl, h1]
        exact div_mem (add_mem hsE hm₁) h3E
      · rw [show ((⟨2, by omega⟩ : Fin 3)) = 2 from rfl, h2]
        exact div_mem (add_mem hsE hm₂) h3E
  have hfd : FiniteDimensional E (FunField K 3) := by
    have : FiniteDimensional E E₁ := IntermediateField.adjoin.finiteDimensional hint
    rw [htop] at this
    exact (IntermediateField.topEquiv (F := E) (E := FunField K 3)).toLinearEquiv.finiteDimensional
  refine IsMinimalBasis.of_finrank_le basis_mem_genusField ?_
  rw [card_A₃, ← IntermediateField.finrank_top', ← htop]
  exact hfin

end CharZero

end Cyclic

end Noether
