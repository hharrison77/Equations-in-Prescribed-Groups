import EquationsInPrescribedGroups.Section2.Criterion

/-!
# Noether's reduction to `n − 2` indeterminates (§2)

Noether: "for equations of degree `n`, the problem can be reduced to one in `n − 2`
indeterminates." With `yᵢ = xᵢ − σ₁/n` (the linear Tschirnhaus transformation), `τₖ = σₖ(y)` and
`φ₂ = τ₃/τ₂`, every `Γ`-invariant rational function is a rational function of `σ₁`, `φ₂` and the
`Γ`-invariant functions of degree zero in the `yᵢ`, i.e. the invariants of `Γ` that lie in the
field `N = K(y₁/y₀, …, y_{n−1}/y₀)` of the ratios `y₀ : y₁ : ⋯ : y_{n−1}` (which, because of
`∑ yᵢ = 0`, has transcendence degree `n − 2`):

  `K(x)^Γ = K(σ₁, φ₂) ⊔ (K(x)^Γ ⊓ N)`.

Hence a minimal basis for the degree-zero invariants (`n − 2` functions) together with `σ₁, φ₂`
gives a minimal basis of `K(x)^Γ`.

We assume characteristic `0` (the paper works over number fields) and `n ≥ 3`.

Proof (a degree count instead of Noether's induction on homogeneous forms). Let
`M = K(σ₁, φ₂) ⊔ (K(x)^Γ ⊓ N) ⊆ K(x)^Γ`. Since `φ₂ = y₀ · τ₃(y/y₀)/τ₂(y/y₀)`, we have
`K(x) = M ⊔ N`, so `[K(x) : M] ≤ [N : M ⊓ N] ≤ [N : K(x)^Γ ⊓ N]`. As `N` is stable under all
permutations, each `θ ∈ N` is a root of `∏_{γ ∈ Γ} (X − γθ)`, whose coefficients lie in
`K(x)^Γ ⊓ N`; with a primitive element this gives `[N : K(x)^Γ ⊓ N] ≤ |Γ| = [K(x) : K(x)^Γ]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open scoped Polynomial
open MvPolynomial (rename)
open Finset (univ)

namespace Multiset

variable {R S : Type*} [CommRing R] [CommRing S]

theorem esymm_map_ringHom (f : R →+* S) (s : Multiset R) (k : ℕ) :
    f (s.esymm k) = (s.map f).esymm k := by
  simp only [esymm, map_multiset_sum, Multiset.map_map, powersetCard_map]
  congr 1
  refine Multiset.map_congr rfl fun t _ => ?_
  simp [map_multiset_prod]

theorem esymm_cons_succ (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp only [esymm, powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, prod_cons, Multiset.sum_map_mul_left]

theorem esymm_replicate_zero (m k : ℕ) : (replicate m (0 : R)).esymm (k + 1) = 0 := by
  induction m with
  | zero => exact esymm_of_card_lt (by simp)
  | succ m ih => rw [replicate_succ, esymm_cons_succ, ih]; simp

end Multiset

namespace Noether

namespace Reduction

variable (K : Type*) [Field K] (n : ℕ)

/-- `yᵢ = xᵢ − σ₁/n`, as a polynomial. -/
def YP (i : Fin n) : MvPolynomial (Fin n) K :=
  .X i - .C ((n : K)⁻¹) * ∑ j, .X j

/-- `yᵢ = xᵢ − σ₁/n`. -/
def y (i : Fin n) : FunField K n := algebraMap _ _ (YP K n i)

/-- `σ₁ = x₀ + ⋯ + x_{n−1}`. -/
def s₁ : FunField K n := algebraMap _ _ (∑ j, (MvPolynomial.X j : MvPolynomial (Fin n) K))

/-- `τₖ = σₖ(y)`. -/
def τ (k : ℕ) : FunField K n := (univ.val.map (y K n)).esymm k

/-- Noether's second basis function `φ₂ = τ₃/τ₂`. -/
def φ₂ : FunField K n := τ K n 3 / τ K n 2

variable {n}

/-- The ratios `yᵢ/y₀`. -/
def r [NeZero n] (i : Fin n) : FunField K n := y K n i / y K n 0

/-- The field `N = K(yᵢ/y₀)` of rational functions of degree zero in the `yᵢ`. -/
def N [NeZero n] : IntermediateField K (FunField K n) :=
  IntermediateField.adjoin K (Set.range (r K))

/-- `τₖ` of the ratios. -/
def ρ [NeZero n] (k : ℕ) : FunField K n := (univ.val.map (r K)).esymm k

/-! ### Non-vanishing of `y₀`, `τ₂`, `τ₃` -/

section NonVanishing

variable {K} [CharZero K]

theorem y_eq_algebraMap (i : Fin n) : y K n i = algebraMap _ _ (YP K n i) := rfl

theorem τ_eq_algebraMap (k : ℕ) :
    τ K n k = algebraMap _ (FunField K n) ((univ.val.map (YP K n)).esymm k) := by
  rw [Multiset.esymm_map_ringHom, Multiset.map_map]; rfl

/-- The test point `(1, 1, −2, 0, …, 0)`. -/
def pt (m : ℕ) : Fin (m + 3) → K := Fin.cons 1 (Fin.cons 1 (Fin.cons (-2) 0))

theorem sum_pt (m : ℕ) : ∑ i, pt (K := K) m i = 0 := by
  simp [pt, Fin.sum_univ_succ]; norm_num

theorem eval_YP (m : ℕ) (i : Fin (m + 3)) : MvPolynomial.eval (pt m) (YP K (m + 3) i) = pt m i := by
  simp [YP, sum_pt]

theorem map_pt (m : ℕ) :
    univ.val.map (pt (K := K) m) = 1 ::ₘ 1 ::ₘ (-2) ::ₘ Multiset.replicate m 0 := by
  rw [Fin.univ_val_map]
  simp [pt, List.ofFn_succ, Fin.cons_succ, List.ofFn_const, ← Multiset.cons_coe,
    ← Multiset.coe_replicate]

theorem eval_esymm (m k : ℕ) :
    MvPolynomial.eval (pt m) ((univ.val.map (YP K (m + 3))).esymm k) =
      (univ.val.map (pt (K := K) m)).esymm k := by
  rw [Multiset.esymm_map_ringHom, Multiset.map_map]
  congr 2
  funext i
  exact eval_YP m i

theorem y_zero_ne_zero [NeZero n] (hn : 3 ≤ n) : y K n 0 ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [y_eq_algebraMap, Ne, map_eq_zero_iff _ FunField.algebraMap_injective]
  intro h
  have := eval_YP (K := K) m 0
  rw [h] at this
  simp [pt] at this

theorem τ_two_ne_zero (hn : 3 ≤ n) : τ K n 2 ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [τ_eq_algebraMap, Ne, map_eq_zero_iff _ FunField.algebraMap_injective]
  intro h
  have := eval_esymm (K := K) m 2
  rw [h, map_pt] at this
  norm_num [Multiset.esymm_cons_succ, Multiset.esymm_replicate_zero] at this

theorem τ_three_ne_zero (hn : 3 ≤ n) : τ K n 3 ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [τ_eq_algebraMap, Ne, map_eq_zero_iff _ FunField.algebraMap_injective]
  intro h
  have := eval_esymm (K := K) m 3
  rw [h, map_pt] at this
  norm_num [Multiset.esymm_cons_succ, Multiset.esymm_replicate_zero] at this

end NonVanishing

/-! ### Permutations -/

section Perm

theorem rename_YP (π : Equiv.Perm (Fin n)) (i : Fin n) :
    rename π (YP K n i) = YP K n (π i) := by
  simp only [YP, map_sub, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C, map_sum]
  rw [Equiv.sum_comp π (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) K))]

theorem smul_y (π : Equiv.Perm (Fin n)) (i : Fin n) : π • y K n i = y K n (π i) := by
  rw [y, FunField.smul_algebraMap, rename_YP]; rfl

theorem smul_s₁ (π : Equiv.Perm (Fin n)) : π • s₁ K n = s₁ K n := by
  rw [s₁, FunField.smul_algebraMap]
  congr 1
  simp only [map_sum, MvPolynomial.rename_X]
  exact Equiv.sum_comp π (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) K))

theorem smul_τ (π : Equiv.Perm (Fin n)) (k : ℕ) : π • τ K n k = τ K n k := by
  have h : π • τ K n k = (MulSemiringAction.toRingHom _ (FunField K n) π) (τ K n k) := rfl
  have hf : (⇑(MulSemiringAction.toRingHom _ (FunField K n) π) ∘ y K n) = y K n ∘ π :=
    funext (smul_y K π)
  rw [h, τ, Multiset.esymm_map_ringHom, Multiset.map_map, hf, ← Multiset.map_map,
    Multiset.map_univ_val_equiv]

theorem smul_φ₂ (π : Equiv.Perm (Fin n)) : π • φ₂ K n = φ₂ K n := by
  rw [φ₂, smul_div₀', smul_τ, smul_τ]

variable {K}

theorem smul_r [NeZero n] (h0 : y K n 0 ≠ 0) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    π • r K i = r K (π i) / r K (π 0) := by
  rw [r, smul_div₀', smul_y, smul_y, r, r, div_div_div_cancel_right₀ h0]

theorem smul_mem_N [NeZero n] (h0 : y K n 0 ≠ 0) (π : Equiv.Perm (Fin n)) {z : FunField K n}
    (hz : z ∈ N K) : π • z ∈ N K := by
  let f := (FunField.permAut K n π).toAlgHom
  have hle : N K ≤ (N K).comap f := by
    rw [N, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_comap]
    change π • r K i ∈ N K
    rw [smul_r h0]
    exact div_mem (IntermediateField.subset_adjoin K _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin K _ ⟨_, rfl⟩)
  exact IntermediateField.mem_comap.1 (hle hz)

end Perm

/-! ### Homogeneity -/

section Homogeneity

variable {K}

theorem y_eq_mul [NeZero n] (h0 : y K n 0 ≠ 0) (i : Fin n) : y K n i = y K n 0 * r K i := by
  rw [r, mul_div_cancel₀ _ h0]

theorem τ_eq_pow_mul [NeZero n] (h0 : y K n 0 ≠ 0) (k : ℕ) :
    τ K n k = y K n 0 ^ k * ρ K k := by
  rw [ρ, ← smul_eq_mul, Multiset.pow_smul_esymm, Multiset.map_map, τ]
  congr 2
  funext i
  simp [y_eq_mul h0 i]

theorem ρ_mem_N [NeZero n] (k : ℕ) : ρ (n := n) K k ∈ N (n := n) K := by
  rw [ρ, Multiset.esymm]
  refine IntermediateField.multiset_sum_mem (N (n := n) K) _ fun a ha => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 ha
  refine IntermediateField.multiset_prod_mem (N (n := n) K) _ fun b hb => ?_
  have hb' := Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hb
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hb'
  exact IntermediateField.subset_adjoin K _ ⟨i, rfl⟩

end Homogeneity

/-! ### The reduction theorem -/

section Main

variable {K} [CharZero K]

/-- `xᵢ = yᵢ + σ₁/n`. -/
theorem X_eq (i : Fin n) :
    FunField.X i = y K n i + algebraMap K (FunField K n) ((n : K)⁻¹) * s₁ K n := by
  rw [y, YP, s₁, FunField.X, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
    (FunField K n), ← map_mul, ← map_add]
  congr 1
  rw [MvPolynomial.algebraMap_eq]
  ring

/-- `K(x) = K(σ₁, φ₂) ⊔ N`. -/
theorem adjoin_sup_N_eq_top [NeZero n] (hn : 3 ≤ n) (M : IntermediateField K (FunField K n))
    (hs : s₁ K n ∈ M) (hφ : φ₂ K n ∈ M) : M ⊔ N K = ⊤ := by
  have h0 := y_zero_ne_zero (K := K) hn
  have hρ3 : ρ (n := n) K 3 ≠ 0 := by
    intro h; apply τ_three_ne_zero (K := K) hn; rw [τ_eq_pow_mul h0, h, mul_zero]
  have hρ2 : ρ (n := n) K 2 ≠ 0 := by
    intro h; apply τ_two_ne_zero (K := K) hn; rw [τ_eq_pow_mul h0, h, mul_zero]
  have hy0 : y K n 0 = φ₂ K n * ρ K 2 / ρ K 3 := by
    rw [φ₂, τ_eq_pow_mul h0, τ_eq_pow_mul h0]
    field_simp
  set T := M ⊔ N K
  have hM : ∀ z ∈ M, z ∈ T := fun z hz => (le_sup_left : M ≤ T) hz
  have hN : ∀ z ∈ N K, z ∈ T := fun z hz => (le_sup_right : N K ≤ T) hz
  apply IntermediateField.toSubfield_injective
  rw [IntermediateField.top_toSubfield]
  refine FunField.subfield_eq_top ?_ ?_
  · rintro _ ⟨k, rfl⟩
    exact T.algebraMap_mem k
  · intro i
    change FunField.X i ∈ T
    rw [X_eq, y_eq_mul h0, hy0]
    refine add_mem (mul_mem (div_mem (mul_mem (hM _ hφ) (hN _ (ρ_mem_N 2)))
      (hN _ (ρ_mem_N 3))) (hN _ (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)))
      (mul_mem (T.algebraMap_mem _) (hM _ hs))

/-- Every element of `N` is a root of a monic polynomial of degree `|Γ|` with coefficients in
`K(x)^Γ ⊓ N`, namely `∏_{γ ∈ Γ} (X − γθ)`. -/
theorem exists_orbitPoly [NeZero n] (hn : 3 ≤ n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    {θ : FunField K n} (hθ : θ ∈ N K) :
    ∃ Q : (↥(genusField (K := K) Γ ⊓ N K))[X], Q.Monic ∧ Q.natDegree = Nat.card Γ ∧
      Polynomial.aeval θ Q = 0 := by
  classical
  have h0 := y_zero_ne_zero (K := K) hn
  set B := genusField (K := K) Γ ⊓ N K
  set P : (FunField K n)[X] := ∏ γ : Γ, (Polynomial.X - Polynomial.C ((γ : Equiv.Perm (Fin n)) • θ))
  have hmon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun γ _ => Polynomial.monic_X_sub_C _
  have hdeg : P.natDegree = Nat.card Γ := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun γ _ => Polynomial.monic_X_sub_C _]
    simp [Nat.card_eq_fintype_card]
  have hroot : P.eval θ = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
  -- the coefficients lie in `N`
  have hPN : P ∈ Polynomial.lifts (algebraMap (N K) (FunField K n)) :=
    Subsemiring.prod_mem _ fun γ _ => (Polynomial.mem_lifts _).2
      ⟨Polynomial.X - Polynomial.C (⟨_, smul_mem_N h0 γ hθ⟩ : N K), by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl⟩
  -- the coefficients are `Γ`-invariant
  have hPΓ : ∀ π ∈ Γ, P.map (MulSemiringAction.toRingHom _ (FunField K n) π) = P := by
    intro π hπ
    rw [Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft (⟨π, hπ⟩ : Γ)) _ _ fun γ => ?_
    simp [mul_smul]
  have hlifts : P ∈ Polynomial.lifts (algebraMap B (FunField K n)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    have hkN : P.coeff k ∈ N K := by
      obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hPN k
      rw [← hc]; exact c.2
    have hkF : P.coeff k ∈ genusField (K := K) Γ := by
      rw [mem_genusField]
      intro π hπ
      have := congrArg (fun p : (FunField K n)[X] => p.coeff k) (hPΓ π hπ)
      rwa [Polynomial.coeff_map] at this
    exact ⟨⟨_, ⟨hkF, hkN⟩⟩, rfl⟩
  obtain ⟨Q, hQP, hQdeg, hQmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts hmon
  refine ⟨Q, hQmon, ?_, ?_⟩
  · rw [← hdeg]; exact Polynomial.natDegree_eq_of_degree_eq hQdeg
  · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQP, hroot]

/-- `[N : K(x)^Γ ⊓ N] ≤ |Γ|`. -/
theorem finrank_N_le [NeZero n] (hn : 3 ≤ n) (Γ : Subgroup (Equiv.Perm (Fin n))) :
    FiniteDimensional (↥(genusField (K := K) Γ ⊓ N K))
      (IntermediateField.extendScalars (inf_le_right : genusField (K := K) Γ ⊓ N K ≤ N K)) ∧
    Module.finrank (↥(genusField (K := K) Γ ⊓ N K))
      (IntermediateField.extendScalars (inf_le_right : genusField (K := K) Γ ⊓ N K ≤ N K)) ≤
      Nat.card Γ := by
  set B := genusField (K := K) Γ ⊓ N K
  set N' := IntermediateField.extendScalars (inf_le_right : B ≤ N K)
  have hint : ∀ θ ∈ N (n := n) K, IsIntegral B θ := by
    intro θ hθ
    obtain ⟨Q, hQ, -, hQθ⟩ := exists_orbitPoly hn Γ hθ
    exact ⟨Q, hQ, by rw [← Polynomial.aeval_def]; exact hQθ⟩
  have hN' : N' = IntermediateField.adjoin B (Set.range (r (n := n) K)) :=
    IntermediateField.extendScalars_adjoin _
  have hfd : FiniteDimensional B N' := by
    rw [hN']
    exact IntermediateField.finiteDimensional_adjoin fun x hx =>
      hint x (by obtain ⟨i, rfl⟩ := hx; exact IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
  refine ⟨hfd, ?_⟩
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap K B).injective
  have : Algebra.IsAlgebraic B N' := Algebra.IsAlgebraic.of_finite B N'
  have : Algebra.IsSeparable B N' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨α, hα⟩ := Field.exists_primitive_element B N'
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq B α).1 hα,
    IntermediateField.minpoly_eq]
  obtain ⟨Q, hQ, hQdeg, hQθ⟩ := exists_orbitPoly hn Γ (show (α : FunField K n) ∈ N K from α.2)
  rw [← hQdeg]
  exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero B _ hQ.ne_zero hQθ)

/-- **Noether's reduction** (§2): for `n ≥ 3` in characteristic zero,
`K(x)^Γ = K(σ₁, φ₂) ⊔ (K(x)^Γ ⊓ N)`, where `φ₂ = τ₃/τ₂` and `N = K(y₁/y₀, …)` is the field of
functions of degree zero in `yᵢ = xᵢ − σ₁/n`. -/
theorem genusField_eq [NeZero n] (hn : 3 ≤ n) (Γ : Subgroup (Equiv.Perm (Fin n))) :
    genusField (K := K) Γ =
      IntermediateField.adjoin K {s₁ K n, φ₂ K n} ⊔ (genusField (K := K) Γ ⊓ N K) := by
  set F := genusField (K := K) Γ
  set B := F ⊓ N K
  set M := IntermediateField.adjoin K {s₁ K n, φ₂ K n} ⊔ B
  have hMF : M ≤ F := by
    refine sup_le ?_ inf_le_left
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, mem_genusField] <;> intro π _
    · exact smul_s₁ K π
    · exact smul_φ₂ K π
  have hsM : s₁ K n ∈ M :=
    (le_sup_left : _ ≤ M) (IntermediateField.subset_adjoin K _ (by simp))
  have hφM : φ₂ K n ∈ M :=
    (le_sup_left : _ ≤ M) (IntermediateField.subset_adjoin K _ (by simp))
  have htop := adjoin_sup_N_eq_top hn M hsM hφM
  obtain ⟨hfd, hfin⟩ := finrank_N_le (K := K) hn Γ
  have hpos : 0 < Module.finrank B
      (IntermediateField.extendScalars (inf_le_right : B ≤ N K)) := Module.finrank_pos
  have h1 : B.relfinrank (N K) = Module.finrank B
      (IntermediateField.extendScalars (inf_le_right : B ≤ N K)) :=
    IntermediateField.relfinrank_eq_finrank_of_le _
  have h2 : M.relfinrank (N K) ∣ B.relfinrank (N K) :=
    IntermediateField.relfinrank_dvd_of_le_left (N K) (le_sup_right : B ≤ M)
  have hne : M.relfinrank (N K) ≠ 0 := fun h => by
    rw [h, zero_dvd_iff, h1] at h2; omega
  have h3 := IntermediateField.relfinrank_sup_left_le hne
  rw [htop, IntermediateField.relfinrank_top_right] at h3
  have hML : Module.finrank M (FunField K n) ≤ Nat.card Γ :=
    h3.trans ((Nat.le_of_dvd (h1 ▸ hpos) h2).trans (h1 ▸ hfin))
  have hlt : M.relrank (N K) < Cardinal.aleph0 := by
    refine (IntermediateField.relrank_le_of_le_left (N K) (le_sup_right : B ≤ M)).trans_lt ?_
    rw [IntermediateField.relrank_eq_rank_of_le (inf_le_right : B ≤ N K)]
    exact Module.rank_lt_aleph0 _ _
  have hrk := IntermediateField.relrank_sup_left_le hlt
  rw [htop, IntermediateField.relrank_top_right] at hrk
  have : FiniteDimensional M (FunField K n) := Module.rank_lt_aleph0_iff.1 (hrk.trans_lt hlt)
  refine (IntermediateField.eq_of_le_of_finrank_le' hMF ?_).symm
  rw [finrank_genusField]; exact hML

end Main

end Reduction

end Noether
