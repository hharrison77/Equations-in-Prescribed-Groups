import EquationsInPrescribedGroups.GroupOfEquation

/-!
# Minimal bases and the generic equation (§1, nos. 2–3)

A **minimal basis** of Lagrange's genus domain `K(x)^Γ` is a family of algebraically independent
functions `φ₁, …, φₙ` with `K(x)^Γ = K(φ₁, …, φₙ)`. Given one, `λᵢ ↦ φᵢ` identifies the field
`K(λ₁, …, λₙ)` of rational functions in independent parameters with `K(x)^Γ`, and the elementary
symmetric functions become rational functions of the parameters (Noether's identities (5)):
`σₖ(x) = Fₖ(φ₁(x), …, φₙ(x))`.

The **generic equation** (Noether's (9)) is
`f(X) = Xⁿ − F₁(λ) Xⁿ⁻¹ + F₂(λ) Xⁿ⁻² − ⋯ ± Fₙ(λ)`.

## Main results

* `Noether.IsMinimalBasis.hasGroup_genericPoly` : **§1, Theorem, part (a) over `Ω`.**
  The generic equation has group `Γ` over `K(λ₁, …, λₙ)`.
-/

noncomputable section

open scoped Polynomial
open MvPolynomial (aeval esymm rename aeval_esymm_eq_multiset_esymm rename_esymm)

namespace Noether


variable {K : Type*} [Field K] {n : ℕ}

/-- `K(x₁, …, xₙ)` is generated as a field by the indeterminates. -/
theorem FunField.adjoin_X_eq_top :
    IntermediateField.adjoin K (Set.range (FunField.X : Fin n → FunField K n)) = ⊤ := by
  rw [eq_top_iff]
  intro r _
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K) r
  have key : ∀ p : MvPolynomial (Fin n) K,
      algebraMap _ (FunField K n) p ∈ IntermediateField.adjoin K (Set.range (FunField.X (K := K))) := by
    intro p
    rw [← FunField.aeval_X]
    have := IntermediateField.algebra_adjoin_le_adjoin K (Set.range (FunField.X (K := K) (n := n)))
    apply this
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  exact div_mem (key p) (key q)

/-- The elementary symmetric function `σₖ(x₁, …, xₙ)` as an element of `K(x)`. -/
def esymmX (K : Type*) [Field K] (n k : ℕ) : FunField K n :=
  algebraMap _ _ (MvPolynomial.esymm (Fin n) K k)

theorem esymmX_eq_multiset_esymm (k : ℕ) :
    esymmX K n k = ((Finset.univ : Finset (Fin n)).val.map FunField.X).esymm k := by
  rw [esymmX, ← FunField.aeval_X, aeval_esymm_eq_multiset_esymm]

/-- The elementary symmetric functions lie in every genus field. -/
theorem esymmX_mem_genusField (Γ : Subgroup (Equiv.Perm (Fin n))) (k : ℕ) :
    esymmX K n k ∈ genusField (K := K) Γ := by
  rw [mem_genusField]
  intro π _
  rw [esymmX, FunField.smul_algebraMap, rename_esymm]

/-- **Vieta**: `∏ (X − xᵢ) = Σₖ (−1)ᵏ σₖ(x) Xⁿ⁻ᵏ`. -/
theorem prod_X_sub_X_eq :
    ∏ i, (Polynomial.X - Polynomial.C (FunField.X i : FunField K n)) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-1) ^ k * esymmX K n k) * Polynomial.X ^ (n - k) := by
  have := Multiset.prod_X_sub_X_eq_sum_esymm ((Finset.univ : Finset (Fin n)).val.map (FunField.X (K := K)))
  simp only [Multiset.map_map, Function.comp_def, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin] at this
  rw [Finset.prod_eq_multiset_prod, this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [esymmX_eq_multiset_esymm, map_mul, map_pow, map_neg, map_one, mul_assoc]

/-- A **minimal basis** of Lagrange's genus domain `K(x)^Γ`: algebraically independent
`φ₁, …, φₙ` with `K(x)^Γ = K(φ₁, …, φₙ)`. -/
structure IsMinimalBasis (Γ : Subgroup (Equiv.Perm (Fin n))) (φ : Fin n → FunField K n) :
    Prop where
  algebraicIndependent : AlgebraicIndependent K φ
  adjoin_eq : IntermediateField.adjoin K (Set.range φ) = genusField Γ

namespace IsMinimalBasis

variable {Γ : Subgroup (Equiv.Perm (Fin n))} {φ : Fin n → FunField K n}
  (hφ : IsMinimalBasis Γ φ)

/-- The isomorphism `K(λ₁, …, λₙ) ≃ K(x)^Γ`, `λᵢ ↦ φᵢ`. -/
def paramEquiv : FunField K n ≃ₐ[K] genusField (K := K) Γ :=
  hφ.algebraicIndependent.aevalEquivField.trans (IntermediateField.equivOfEq hφ.adjoin_eq)

theorem paramEquiv_algebraMap (p : MvPolynomial (Fin n) K) :
    (hφ.paramEquiv (algebraMap _ _ p) : FunField K n) = aeval φ p := by
  simp [paramEquiv]

theorem paramEquiv_X (i : Fin n) : (hφ.paramEquiv (FunField.X i) : FunField K n) = φ i := by
  rw [FunField.X, paramEquiv_algebraMap, MvPolynomial.aeval_X]

/-- The rational functions `Fₖ(λ₁, …, λₙ)` with `σₖ(x) = Fₖ(φ₁(x), …, φₙ(x))`
(Noether's identities (5)). -/
def coeff (k : ℕ) : FunField K n :=
  hφ.paramEquiv.symm ⟨esymmX K n k, esymmX_mem_genusField Γ k⟩

/-- Noether's identities (5): `σₖ(x) = Fₖ(φ(x))`. -/
theorem paramEquiv_coeff (k : ℕ) : (hφ.paramEquiv (hφ.coeff k) : FunField K n) = esymmX K n k := by
  simp [coeff]

/-- The **generic equation** `f(X) = Xⁿ − F₁(λ)Xⁿ⁻¹ + ⋯ ± Fₙ(λ)` over `K(λ₁, …, λₙ)`
(Noether's (9)). -/
def genericPoly : (FunField K n)[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C ((-1) ^ k * hφ.coeff k) * Polynomial.X ^ (n - k)

/-- The polynomial `∏ (X − xᵢ)`, whose coefficients lie in the genus field. -/
def rootPoly : (genusField (K := K) Γ)[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C ((-1) ^ k * (⟨esymmX K n k,
    esymmX_mem_genusField Γ k⟩ : genusField (K := K) Γ)) * Polynomial.X ^ (n - k)

theorem rootPoly_map :
    (rootPoly (K := K) (Γ := Γ)).map (algebraMap _ (FunField K n)) =
      ∏ i, (Polynomial.X - Polynomial.C (FunField.X i)) := by
  rw [prod_X_sub_X_eq, rootPoly, Polynomial.map_sum]
  simp

theorem genericPoly_eq_map : hφ.genericPoly = (rootPoly (K := K) (Γ := Γ)).map
    (hφ.paramEquiv.symm : genusField (K := K) Γ →+* FunField K n) := by
  simp [genericPoly, rootPoly, Polynomial.map_sum, coeff]

/-- Substituting `λ = φ(x)` in the generic equation gives `∏ (X − xᵢ)`. -/
theorem genericPoly_map_paramEquiv :
    (hφ.genericPoly.map (hφ.paramEquiv : FunField K n →+* genusField (K := K) Γ)).map
      (algebraMap _ (FunField K n)) = ∏ i, (Polynomial.X - Polynomial.C (FunField.X i)) := by
  rw [genericPoly_eq_map, Polynomial.map_map]
  convert rootPoly_map (K := K) (Γ := Γ)
  ext; simp

/-- The roots `x₁, …, xₙ` realize the group `Γ` for `∏ (X − xᵢ)` over the genus field. -/
theorem isRootSystem_rootPoly :
    IsRootSystem (rootPoly (K := K) (Γ := Γ)) Γ (FunField.X : Fin n → FunField K n) := by
  refine IsRootSystem.of_finrank_le _ Γ _ FunField.X_injective rootPoly_map ?_
    (fun π => IsGaloisGroup.mulEquivAlgEquiv Γ (genusField (K := K) Γ) (FunField K n) π)
    (fun π i => by simp [IsGaloisGroup.mulEquivAlgEquiv_apply_apply, Subgroup.smul_def])
    (finrank_genusField Γ).le
  exact adjoin_eq_top_of_le FunField.adjoin_X_eq_top _

/-- **§1, Theorem (a), over `Ω`.** If `K(x)^Γ` has a minimal basis, the generic equation
`f(X) = Xⁿ − F₁(λ)Xⁿ⁻¹ + ⋯ ± Fₙ(λ)` has the group `Γ` over `K(λ₁, …, λₙ)`. -/
theorem hasGroup_genericPoly : HasGroup hφ.genericPoly Γ := by
  rw [genericPoly_eq_map]
  exact HasGroup.map_ringEquiv ⟨_, inferInstance, inferInstance, FunField.X, isRootSystem_rootPoly⟩
    hφ.paramEquiv.symm.toRingEquiv

end IsMinimalBasis

end Noether
