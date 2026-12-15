import EquationsInPrescribedGroups.GenericEquation
import EquationsInPrescribedGroups.Transcendence

/-!
# Extending the domain of rationality `Ω ⊆ Ω*` (§1, no. 3)

Noether's theorem asserts that the generic equation has the group `Γ` not only over
`Ω(λ₁, …, λₙ)` but over `Ω*(λ₁, …, λₙ)` for every number field `Ω* ⊇ Ω`: "for by 2 the group is
not reduced under the substitution `λᵢ = φᵢ(x)` even after `Ω*` is adjoined". The content of this
remark is that a minimal basis over `Ω` remains a minimal basis over `Ω*`; we prove it with a
degree count: a primitive element `θ` of `Ω(x)/Ω(φ)` still generates `Ω*(x)/Ω*(φ)`, so
`[Ω*(x) : Ω*(φ)] ≤ |Γ| = [Ω*(x) : Ω*(x)^Γ]`.

## Main definitions

* `Noether.FunField.baseChange K' : K(x) →+* K'(x)` for a field extension `K'/K`.

## Main results

* `Noether.IsMinimalBasis.baseChange` : a minimal basis of `K(x)^Γ` is a minimal basis of
  `K'(x)^Γ`.
* `Noether.IsMinimalBasis.hasGroup_genericPoly_map` : **§1, Theorem (a), over `Ω*`.**
  The generic equation has the group `Γ` over `Ω*(λ₁, …, λₙ)`.
-/

noncomputable section

open scoped Polynomial

namespace Noether

variable {K : Type*} [Field K] (K' : Type*) [Field K'] [Algebra K K'] {n : ℕ}

namespace FunField

theorem baseChange_injective_aux :
    Function.Injective ((algebraMap (MvPolynomial (Fin n) K') (FunField K' n)).comp
      (MvPolynomial.map (algebraMap K K') : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K')) :=
  algebraMap_injective.comp (MvPolynomial.map_injective _ (algebraMap K K').injective)

/-- Extension of constants `K(x₁, …, xₙ) → K'(x₁, …, xₙ)`. -/
def baseChange : FunField K n →+* FunField K' n :=
  IsFractionRing.lift (K := FunField K n) (baseChange_injective_aux (K := K) K')

variable {K'}

@[simp]
theorem baseChange_algebraMap (p : MvPolynomial (Fin n) K) :
    baseChange K' (algebraMap _ (FunField K n) p) =
      algebraMap _ _ (MvPolynomial.map (algebraMap K K') p) :=
  IsFractionRing.lift_algebraMap (K := FunField K n) (baseChange_injective_aux (K := K) K') p

@[simp]
theorem baseChange_X (i : Fin n) : baseChange K' (X i : FunField K n) = X i := by
  simp [X]

theorem baseChange_injective : Function.Injective (baseChange K' : FunField K n →+* _) :=
  (baseChange K').injective

theorem baseChange_algebraMap_const (c : K) :
    baseChange K' (algebraMap K (FunField K n) c) = algebraMap K' _ (algebraMap K K' c) := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K), baseChange_algebraMap,
    MvPolynomial.algebraMap_eq, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

theorem baseChange_smul (π : Equiv.Perm (Fin n)) (r : FunField K n) :
    baseChange K' (π • r) = π • baseChange K' r := by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K) r
  rw [smul_div₀', map_div₀, map_div₀, smul_div₀']
  simp [MvPolynomial.map_rename]

theorem baseChange_aeval (ψ : Fin n → FunField K n) (P : MvPolynomial (Fin n) K) :
    baseChange K' (MvPolynomial.aeval ψ P) =
      MvPolynomial.aeval (baseChange K' ∘ ψ) (MvPolynomial.map (algebraMap K K') P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.map_C]
    exact baseChange_algebraMap_const a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

end FunField

open FunField

variable {K'}

theorem esymmX_baseChange (k : ℕ) :
    baseChange K' (esymmX K n k) = esymmX K' n k := by
  rw [esymmX, baseChange_algebraMap, MvPolynomial.map_esymm, esymmX]

namespace IsMinimalBasis

variable {Γ : Subgroup (Equiv.Perm (Fin n))} {φ : Fin n → FunField K n}
  (hφ : IsMinimalBasis Γ φ)
include hφ

omit [Algebra K K'] in
theorem mem_genusField (i : Fin n) : φ i ∈ genusField (K := K) Γ :=
  hφ.adjoin_eq ▸ IntermediateField.subset_adjoin K _ ⟨i, rfl⟩

variable (K')

/-- Every element of the genus field maps into `K'(φ)` under extension of constants. -/
theorem baseChange_mem_adjoin {r : FunField K n} (hr : r ∈ genusField (K := K) Γ) :
    baseChange K' r ∈ IntermediateField.adjoin K' (Set.range (baseChange K' ∘ φ)) := by
  obtain ⟨s, hs⟩ := hφ.paramEquiv.surjective ⟨r, hr⟩
  have hr' : r = (hφ.paramEquiv s : FunField K n) := by rw [hs]
  obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K) s
  have hmem : ∀ P : MvPolynomial (Fin n) K, baseChange K' (MvPolynomial.aeval φ P) ∈
      IntermediateField.adjoin K' (Set.range (baseChange K' ∘ φ)) := by
    intro P
    rw [baseChange_aeval]
    apply IntermediateField.algebra_adjoin_le_adjoin K'
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  rw [hr', map_div₀, IntermediateField.coe_div, paramEquiv_algebraMap, paramEquiv_algebraMap,
    map_div₀]
  exact div_mem (hmem P) (hmem Q)

/-- **A minimal basis stays a minimal basis after extending the domain of rationality.** -/
theorem extend : IsMinimalBasis (K := K') Γ (baseChange K' ∘ φ) := by
  set G := genusField (K := K) Γ
  set G' := genusField (K := K') Γ
  set E' := IntermediateField.adjoin K' (Set.range (baseChange K' ∘ φ))
  -- `K'(φ) ≤ K'(x)^Γ`
  have hle : E' ≤ G' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Noether.mem_genusField]
    intro π hπ
    simp only [Function.comp_apply]
    rw [← baseChange_smul, (Noether.mem_genusField.1 (hφ.mem_genusField i)) π hπ]
  -- a primitive element `θ` of `K(x) / K(x)^Γ`
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element G (FunField K n)
  have hθint : IsIntegral G θ := .of_finite G θ
  set m := minpoly G θ
  have hmdeg : m.natDegree = Nat.card Γ := by
    rw [← IntermediateField.adjoin.finrank hθint, hθ, IntermediateField.finrank_top',
      finrank_genusField]
  -- the coefficient map `K(x)^Γ → K'(φ)`
  let j : G →+* E' := RingHom.codRestrict ((baseChange K').comp (algebraMap G (FunField K n)))
    E' fun g => hφ.baseChange_mem_adjoin K' g.2
  have hj : (algebraMap E' (FunField K' n)).comp j =
      (baseChange K').comp (algebraMap G (FunField K n)) := rfl
  set θ' := baseChange K' θ
  have hpoly : ∀ p : G[X], baseChange K' (Polynomial.aeval θ p) =
      Polynomial.aeval θ' (p.map j) := by
    intro p
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map,
      hj]
  have hroot : Polynomial.aeval θ' (m.map j) = 0 := by
    rw [← hpoly, minpoly.aeval, map_zero]
  have hmap_ne : m.map j ≠ 0 := (Polynomial.map_monic_ne_zero (minpoly.monic hθint))
  have hθ'int : IsIntegral E' θ' := ⟨m.map j, (minpoly.monic hθint).map j, by
    rw [← Polynomial.aeval_def]; exact hroot⟩
  -- `K'(φ)(θ') = K'(x)`
  have htop : IntermediateField.adjoin E' {θ'} = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hX : Set.range (FunField.X : Fin n → FunField K' n) ⊆
        IntermediateField.restrictScalars K' (IntermediateField.adjoin E' {θ'}) := by
      rintro _ ⟨i, rfl⟩
      have hXi : (X i : FunField K n) ∈ IntermediateField.adjoin G {θ} := hθ ▸ trivial
      rw [← IntermediateField.mem_toSubalgebra,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθint.isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval] at hXi
      obtain ⟨p, hp⟩ := hXi
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, ← baseChange_X (K := K), ← hp]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hpoly]
      exact IntermediateField.algebra_adjoin_le_adjoin E' {θ'}
        (Polynomial.aeval_mem_adjoin_singleton E' θ')
    have := (IntermediateField.adjoin_le_iff.2 hX)
    rw [FunField.adjoin_X_eq_top] at this
    exact this trivial
  have hfd : FiniteDimensional E' (FunField K' n) := by
    have := IntermediateField.adjoin.finiteDimensional hθ'int
    rw [htop] at this
    exact (IntermediateField.topEquiv (F := E') (E := FunField K' n)).toLinearEquiv.finiteDimensional
  have hfin : Module.finrank E' (FunField K' n) ≤ Nat.card Γ := by
    rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hθ'int,
      ← hmdeg, ← Polynomial.natDegree_map j]
    exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E' θ' hmap_ne hroot)
  have heq : E' = G' :=
    IntermediateField.eq_of_le_of_finrank_le' hle (by rw [finrank_genusField]; exact hfin)
  exact ⟨FunField.algebraicIndependent_of_finiteDimensional, heq⟩

/-- The rational functions `Fₖ` of the extended basis are the images of those of `φ`. -/
theorem coeff_baseChange (k : ℕ) :
    (hφ.extend K').coeff k = baseChange K' (hφ.coeff k) := by
  -- `paramEquiv` commutes with extension of constants
  have hcomm : ∀ s : FunField K n, ((hφ.extend K').paramEquiv (baseChange K' s) : FunField K' n) =
      baseChange K' (hφ.paramEquiv s : FunField K n) := by
    have : ((algebraMap (genusField (K := K') Γ) (FunField K' n)).comp
          ((hφ.extend K').paramEquiv : FunField K' n →+* _)).comp (baseChange K') =
        (baseChange K').comp ((algebraMap (genusField (K := K) Γ) (FunField K n)).comp
          (hφ.paramEquiv : FunField K n →+* _)) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin n) K))
      refine RingHom.ext fun p => ?_
      simp only [RingHom.comp_apply, RingHom.coe_coe, baseChange_algebraMap]
      rw [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply,
        paramEquiv_algebraMap, paramEquiv_algebraMap, baseChange_aeval]
    exact fun s => DFunLike.congr_fun this s
  apply (hφ.extend K').paramEquiv.injective
  apply Subtype.ext
  rw [hcomm, paramEquiv_coeff, paramEquiv_coeff, esymmX_baseChange]

/-- The generic equation of the extended basis is the generic equation of `φ`, with coefficients
regarded in `Ω*(λ)`. -/
theorem genericPoly_baseChange :
    (hφ.extend K').genericPoly = hφ.genericPoly.map (baseChange K') := by
  simp [genericPoly, Polynomial.map_sum, hφ.coeff_baseChange K']

/-- **§1, Theorem (a), over `Ω*`.** If `Ω(x)^Γ` has a minimal basis, then for every extension
field `Ω* ⊇ Ω`, the generic equation has group `Γ` over `Ω*(λ₁, …, λₙ)`. -/
theorem hasGroup_genericPoly_map : HasGroup (hφ.genericPoly.map (baseChange K')) Γ :=
  hφ.genericPoly_baseChange K' ▸ (hφ.extend K').hasGroup_genericPoly

end IsMinimalBasis

end Noether
