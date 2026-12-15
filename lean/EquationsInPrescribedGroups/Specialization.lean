import EquationsInPrescribedGroups.GenericEquation
import EquationsInPrescribedGroups.Evaluation

/-!
# Every equation with group `Γ` is a specialization of the generic equation (§1, no. 3)

Let `φ` be a minimal basis of `Ω(x)^Γ` and `Ω* ⊇ Ω` a field. Let `g` be an equation over `Ω*`
with group `Γ`, its roots numbered `α₁, …, αₙ` so that the Galois group acts on them as `Γ`.
Noether's argument: the values `λᵢ = φᵢ(α)` are "natural irrationalities belonging to the group",
hence lie in `Ω*`; and substituting `x = α` in the identities `σₖ(x) = Fₖ(φ(x))` shows that the
generic equation specialized at `λ` is `g` — unless a denominator vanishes (the singular case).

## Main results

* `Noether.IsRootSystem.mem_range_of_hasValueAt` : `φᵢ(α) ∈ Ω*` whenever it is defined.
* `Noether.IsMinimalBasis.eq_specialization` : **§1, Theorem (b).** If `φ` is defined at `α`
  and the `Fₖ` are defined at `λ = φ(α)`, then
  `g = Xⁿ − F₁(λ)Xⁿ⁻¹ + ⋯ ± Fₙ(λ)`.
-/

noncomputable section

open scoped Polynomial

namespace Noether

variable {K : Type*} [Field K] {n : ℕ}

/-- **Vieta** at a point: `∏ (X − αᵢ) = Σₖ (−1)ᵏ σₖ(α) Xⁿ⁻ᵏ`. -/
theorem prod_X_sub_C_eq_sum_esymm {L : Type*} [Field L] [Algebra K L] (α : Fin n → L) :
    ∏ i, (Polynomial.X - Polynomial.C (α i)) =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C ((-1) ^ k *
        MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) K k)) * Polynomial.X ^ (n - k) := by
  have := Multiset.prod_X_sub_X_eq_sum_esymm ((Finset.univ : Finset (Fin n)).val.map α)
  simp only [Multiset.map_map, Function.comp_def, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin] at this
  rw [Finset.prod_eq_multiset_prod, this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, map_mul, map_pow, map_neg, map_one, mul_assoc]

namespace IsRootSystem

variable {K' : Type*} [Field K'] {L : Type*} [Field L] [Algebra K' L] {g : K'[X]}
  {Γ : Subgroup (Equiv.Perm (Fin n))} {α : Fin n → L}

/-- The splitting field of an equation with distinct roots is a Galois extension. -/
theorem isGalois (hα : IsRootSystem g Γ α) : IsGalois K' L := by
  have hfd := hα.finiteDimensional
  have hsplit : Polynomial.IsSplittingField K' L g := by
    refine ⟨?_, ?_⟩
    · rw [hα.map_eq_prod]
      exact Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C _
    · rw [eq_top_iff]
      have halg : ∀ x ∈ Set.range α, IsAlgebraic K' x := by
        rintro _ ⟨i, rfl⟩; exact (Algebra.IsAlgebraic.isAlgebraic (R := K') (α i))
      have h := congrArg IntermediateField.toSubalgebra hα.adjoin_eq_top
      rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg,
        IntermediateField.top_toSubalgebra] at h
      rw [← h]
      apply Algebra.adjoin_mono
      rintro _ ⟨i, rfl⟩
      rw [Polynomial.mem_rootSet]
      exact ⟨hα.ne_zero, hα.aeval_eq_zero i⟩
  refine IsGalois.of_separable_splitting_field (p := g) ?_
  rw [← Polynomial.separable_map (algebraMap K' L), hα.map_eq_prod,
    Polynomial.separable_prod_X_sub_C_iff]
  exact hα.injective

/-- Every automorphism of `L/K'` permutes the numbered roots by a permutation of `Γ`. -/
theorem exists_perm (hα : IsRootSystem g Γ α) (σ : L ≃ₐ[K'] L) :
    ∃ π ∈ Γ, ∀ i, σ (α i) = α (π i) := by
  have hroot : ∀ i, ∃ j, σ (α i) = α j := by
    intro i
    have h0 : Polynomial.aeval (σ (α i)) g = 0 := by
      rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, hα.aeval_eq_zero, map_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hα.map_eq_prod,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    exact ⟨j, by simpa [sub_eq_zero] using hj⟩
  choose τ hτ using hroot
  have hτinj : Function.Injective τ := fun i j h =>
    hα.injective (σ.injective (by rw [hτ, hτ, h]))
  let π := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτinj)
  exact ⟨π, (hα.mem_iff π).2 ⟨σ, hτ⟩, hτ⟩

variable [Algebra K K'] [Algebra K L] [IsScalarTower K K' L]

/-- **The values `φ(α)` are rational.** A `Γ`-invariant rational function `r` takes, at a
numbered root system with group `Γ`, a value that lies in the ground field `Ω*`. -/
theorem mem_range_of_hasValueAt (hα : IsRootSystem g Γ α) {r : FunField K n}
    (hr : r ∈ genusField (K := K) Γ) {v : L} (hv : HasValueAt r α v) :
    v ∈ Set.range (algebraMap K' L) := by
  have := hα.isGalois
  have := hα.finiteDimensional
  rw [← IntermediateField.coe_bot, SetLike.mem_coe, IsGalois.mem_bot_iff_fixed]
  intro σ
  obtain ⟨π, hπ, hσ⟩ := hα.exists_perm σ
  -- `σ(v)` is the value of `r` at `σ ∘ α = α ∘ π`, i.e. the value of `π • r = r` at `α`.
  have h1 : HasValueAt r (σ.toAlgHom.restrictScalars K ∘ α) (σ v) := hv.algHom _
  have hcomp : (σ.toAlgHom.restrictScalars K ∘ α) = α ∘ π := funext fun i => hσ i
  rw [hcomp] at h1
  have h2 : HasValueAt (π • r) α (σ v) := by
    obtain ⟨p, q, hpq, hq, hv'⟩ := h1
    refine ⟨MvPolynomial.rename π p, MvPolynomial.rename π q, ?_, ?_, ?_⟩
    · rw [hpq, smul_div₀', FunField.smul_algebraMap, FunField.smul_algebraMap]
    · rwa [MvPolynomial.aeval_rename]
    · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
  rw [(mem_genusField.1 hr) π hπ] at h2
  exact h2.unique hv

end IsRootSystem

namespace IsMinimalBasis

variable {Γ : Subgroup (Equiv.Perm (Fin n))} {φ : Fin n → FunField K n}
  (hφ : IsMinimalBasis Γ φ)

theorem paramEquiv_div (P Q : MvPolynomial (Fin n) K) :
    (hφ.paramEquiv (algebraMap _ _ P / algebraMap _ _ Q) : FunField K n) =
      MvPolynomial.aeval φ P / MvPolynomial.aeval φ Q := by
  rw [map_div₀, IntermediateField.coe_div, paramEquiv_algebraMap, paramEquiv_algebraMap]

variable {K' : Type*} [Field K'] [Algebra K K'] {L : Type*} [Field L] [Algebra K' L]
  [Algebra K L] [IsScalarTower K K' L] {g : K'[X]} {α : Fin n → L}

include hφ in
/-- **§1, Theorem (b), first half**: the parameter values `λᵢ = φᵢ(α)` of an equation with group
`Γ` lie in `Ω*` (wherever they are defined). -/
theorem exists_param (hα : IsRootSystem g Γ α) {μ : Fin n → L}
    (hμ : ∀ i, HasValueAt (φ i) α (μ i)) : ∃ lam : Fin n → K', algebraMap K' L ∘ lam = μ := by
  have h := fun i => hα.mem_range_of_hasValueAt (hφ.adjoin_eq ▸
    IntermediateField.subset_adjoin K _ ⟨i, rfl⟩) (hμ i)
  choose lam hlam using h
  exact ⟨lam, funext hlam⟩

/-- **§1, Theorem (b)** (Noether's (10)–(12)). Let `g` be an equation over `Ω* ⊇ Ω` with
group `Γ`, with roots `α` numbered accordingly. If the minimal basis `φ` is defined at `α` with
values `λ = φ(α) ∈ Ω*`, and the rational functions `Fₖ` are defined at `λ` with values `cₖ`, then
`g = Xⁿ − c₁Xⁿ⁻¹ + c₂Xⁿ⁻² − ⋯ ± cₙ`: the equation `g` is obtained from the generic equation by
specializing the parameters to `λ`. -/
theorem eq_specialization (hα : IsRootSystem g Γ α) {lam : Fin n → K'}
    (hlam : ∀ i, HasValueAt (φ i) α (algebraMap K' L (lam i))) {c : ℕ → K'}
    (hc : ∀ k ≤ n, HasValueAt (hφ.coeff k) lam (c k)) :
    g = ∑ k ∈ Finset.range (n + 1), Polynomial.C ((-1) ^ k * c k) * Polynomial.X ^ (n - k) := by
  -- `σₖ(α) = cₖ`
  have hesymm : ∀ k ≤ n, MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) K k) =
      algebraMap K' L (c k) := by
    intro k hk
    obtain ⟨P, Q, hPQ, hQ, hcPQ⟩ := hc k hk
    -- `σₖ(x) = P(φ)/Q(φ)`
    have hid : esymmX K n k = MvPolynomial.aeval φ P / MvPolynomial.aeval φ Q := by
      rw [← hφ.paramEquiv_coeff, hPQ, paramEquiv_div]
    have hvP := HasValueAt.aeval hlam P
    have hvQ := HasValueAt.aeval hlam Q
    have hcomp : ∀ R : MvPolynomial (Fin n) K,
        MvPolynomial.aeval (fun i => algebraMap K' L (lam i)) R =
          algebraMap K' L (MvPolynomial.aeval lam R) := fun R =>
      MvPolynomial.aeval_algebraMap_apply L lam R
    rw [hcomp] at hvP hvQ
    have hQ' : algebraMap K' L (MvPolynomial.aeval lam Q) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K' L).injective).2 hQ
    have h1 := hvP.div hvQ hQ'
    rw [← hid, ← map_div₀, ← hcPQ] at h1
    have h2 : HasValueAt (esymmX K n k) α (MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) K k)) :=
      HasValueAt.algebraMap_poly _ α
    exact h2.unique h1
  apply Polynomial.map_injective (algebraMap K' L) (algebraMap K' L).injective
  rw [hα.map_eq_prod, prod_X_sub_C_eq_sum_esymm (K := K), Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hesymm k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  simp

end IsMinimalBasis

end Noether
