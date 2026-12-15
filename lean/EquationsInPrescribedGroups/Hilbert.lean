import EquationsInPrescribedGroups.BaseChange
import EquationsInPrescribedGroups.Specialization

/-!
# The manifold of equations with group `Γ` is not lowered by the affect (§1, end of no. 3)

Noether concludes: "Since, by Hilbert's irreducibility theorem, the parameter manifold is not
lowered by excluding those values from `Ω*` that cause a reduction of the group, it follows
further: *From the existence of a minimal basis it follows that the manifold of equations with
group `Γ` over `Ω*` is equal to the manifold of the affect-free equations.*"

Hilbert's irreducibility theorem is not available in Mathlib (and only holds for Hilbertian
fields such as number fields), so we take its consequence for the generic equation as an explicit
hypothesis, `IsMinimalBasis.HilbertProperty`: the parameter values `λ ∈ Ω*ⁿ` for which the
specialized equation is defined and has group `Γ` are not contained in any hypersurface
`D(λ) = 0`. We interpret "manifold not lowered" as Zariski density in the space `Ω*ⁿ` of
coefficient vectors, and derive it (`IsMinimalBasis.manifold_not_lowered`). The key input is that
the `Fₖ(λ)` are algebraically independent, because the `σₖ(x)` are (fundamental theorem on
symmetric functions).
-/

noncomputable section

open scoped Polynomial

namespace Noether

universe u v

variable {K : Type u} [Field K] {n : ℕ}

/-- The monic polynomial `Xⁿ + a₁Xⁿ⁻¹ + ⋯ + aₙ` with coefficient vector `a = (a₁, …, aₙ)`
(indexed from `0`). -/
def monicOfCoeffs {F : Type*} [Field F] (n : ℕ) (a : Fin n → F) : F[X] :=
  Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (n - 1 - i)

/-- Values are compatible with extension of constants of the rational function. -/
theorem HasValueAt.baseChange {K' : Type*} [Field K'] [Algebra K K'] {r : FunField K n}
    {lam : Fin n → K'} {v : K'} (h : HasValueAt r lam v) :
    HasValueAt (FunField.baseChange K' r) lam v := by
  obtain ⟨p, q, rfl, hq, rfl⟩ := h
  refine ⟨MvPolynomial.map (algebraMap K K') p, MvPolynomial.map (algebraMap K K') q, ?_, ?_, ?_⟩
  · rw [map_div₀, FunField.baseChange_algebraMap, FunField.baseChange_algebraMap]
  · rwa [MvPolynomial.aeval_map_algebraMap]
  · rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap]

/-- The elementary symmetric functions `σ₁, …, σₙ` are algebraically independent in `K(x)`. -/
theorem aeval_esymmX_eq_zero {E : MvPolynomial (Fin n) K}
    (h : MvPolynomial.aeval (fun i : Fin n => esymmX K n (i + 1)) E = 0) : E = 0 := by
  have h' : MvPolynomial.aeval (fun i : Fin n => esymmX K n (i + 1)) E =
      algebraMap _ (FunField K n) (MvPolynomial.esymmAlgHom (Fin n) K n E).val := by
    rw [MvPolynomial.esymmAlgHom_apply, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  rw [h', map_eq_zero_iff _ FunField.algebraMap_injective, ZeroMemClass.coe_eq_zero] at h
  exact (MvPolynomial.esymmAlgHom_injective K (by simp)) (h.trans (map_zero _).symm)

namespace IsMinimalBasis

variable {Γ : Subgroup (Equiv.Perm (Fin n))} {φ : Fin n → FunField K n}
  (hφ : IsMinimalBasis Γ φ)

theorem coeff_zero : hφ.coeff 0 = 1 := by
  apply hφ.paramEquiv.injective
  apply Subtype.ext
  rw [paramEquiv_coeff, map_one, IntermediateField.coe_one, esymmX, MvPolynomial.esymm_zero,
    map_one]

/-- **Hilbert's irreducibility theorem, applied to the generic equation**, as a hypothesis on the
field `Ω*`: outside any hypersurface `D(λ) = 0` there are parameter values `λ ∈ Ω*ⁿ` at which
the generic equation can be specialized (all `Fₖ` defined) and keeps the group `Γ`. -/
def HilbertProperty (K' : Type v) [Field K'] [Algebra K K'] : Prop :=
  ∀ D : MvPolynomial (Fin n) K', D ≠ 0 → ∃ lam : Fin n → K', MvPolynomial.eval lam D ≠ 0 ∧
    ∃ c : ℕ → K', (∀ k ≤ n, HasValueAt (hφ.coeff k) lam (c k)) ∧
      HasGroup (∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-1) ^ k * c k) * Polynomial.X ^ (n - k)) Γ

/-- **"The manifold of equations with group `Γ` over `Ω*` is equal to the manifold of the
affect-free equations; the manifold is not lowered by the affect."**

Assuming Hilbert's irreducibility theorem for the generic equation over `Ω*`, the coefficient
vectors `(a₁, …, aₙ) ∈ Ω*ⁿ` of the equations `Xⁿ + a₁Xⁿ⁻¹ + ⋯ + aₙ` with group `Γ` are Zariski
dense in `Ω*ⁿ`: no nonzero polynomial `E` vanishes on all of them. -/
theorem manifold_not_lowered {K' : Type v} [Field K'] [Algebra K K']
    (hH : hφ.HilbertProperty K') (E : MvPolynomial (Fin n) K') (hE : E ≠ 0) :
    ∃ a : Fin n → K', MvPolynomial.eval a E ≠ 0 ∧ HasGroup (monicOfCoeffs n a) Γ := by
  -- the signed coefficient functions `(-1)ᵏ Fₖ(λ)` over `Ω*`
  set s : Fin n → FunField K' n := fun i =>
    (-1) ^ ((i : ℕ) + 1) * FunField.baseChange K' (hφ.coeff ((i : ℕ) + 1)) with hs
  set R := MvPolynomial.aeval s E
  -- the sign change `aᵢ ↦ (-1)^(i+1) aᵢ`, an involution
  set t : Fin n → MvPolynomial (Fin n) K' := fun i =>
    MvPolynomial.C ((-1) ^ ((i : ℕ) + 1)) * MvPolynomial.X i with ht
  have htt : ∀ P : MvPolynomial (Fin n) K', MvPolynomial.aeval t (MvPolynomial.aeval t P) = P := by
    intro P
    rw [MvPolynomial.comp_aeval_apply]
    conv_rhs => rw [← MvPolynomial.aeval_X_left_apply P]
    refine congrArg (fun f => MvPolynomial.aeval f P) (funext fun i => ?_)
    simp only [ht]
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
      ← mul_assoc, ← map_mul, ← mul_pow]
    norm_num
  -- `R ≠ 0`, by algebraic independence of the elementary symmetric functions
  have hR : R ≠ 0 := by
    intro hR0
    set ι := (hφ.extend K').paramEquiv
    let ιv : FunField K' n →ₐ[K'] FunField K' n :=
      (IntermediateField.val _).comp ι.toAlgHom
    have hιv : ∀ x, ιv x = (ι x : FunField K' n) := fun _ => rfl
    have hιs : ∀ i, ιv (s i) = (-1) ^ ((i : ℕ) + 1) * esymmX K' n ((i : ℕ) + 1) := by
      intro i
      show ιv ((-1) ^ ((i : ℕ) + 1) * FunField.baseChange K' (hφ.coeff ((i : ℕ) + 1))) = _
      rw [map_mul, map_pow, map_neg, map_one, hιv, ← hφ.coeff_baseChange K', paramEquiv_coeff]
    have h1 : ιv R = MvPolynomial.aeval (fun i : Fin n => esymmX K' n ((i : ℕ) + 1))
        (MvPolynomial.aeval t E) := by
      rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun f => MvPolynomial.aeval f E) (funext fun i => ?_)
      rw [hιs]
      simp [ht]
    rw [hR0, map_zero] at h1
    have := aeval_esymmX_eq_zero h1.symm
    apply hE
    rw [← htt E, this, map_zero]
  -- write `R = N / D` and apply Hilbert's theorem outside `N D = 0`
  obtain ⟨N, D, hD, hND⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K') R
  have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero hD
  have hN0 : N ≠ 0 := by rintro rfl; apply hR; rw [← hND, map_zero, zero_div]
  obtain ⟨lam, hlam, c, hc, hgrp⟩ := hH (N * D) (mul_ne_zero hN0 hD0)
  rw [map_mul] at hlam
  have hNl := left_ne_zero_of_mul hlam
  have hDl := right_ne_zero_of_mul hlam
  -- the coefficient vector of the specialized equation
  set a : Fin n → K' := fun i => (-1) ^ ((i : ℕ) + 1) * c ((i : ℕ) + 1) with ha
  refine ⟨a, ?_, ?_⟩
  · -- `E(a)` is the value of `R` at `λ`, which is `N(λ)/D(λ) ≠ 0`
    have hsv : ∀ i, HasValueAt (s i) lam (a i) := by
      intro i
      have h1 := (hc ((i : ℕ) + 1) (Nat.succ_le_of_lt i.2)).baseChange (K' := K')
      have h2 := HasValueAt.const (n := n) (((-1) ^ ((i : ℕ) + 1) : K')) lam
      have h3 := h2.mul h1
      simpa [hs, ha] using h3
    have hv1 := HasValueAt.aeval hsv E
    have hv2 : HasValueAt R lam (MvPolynomial.aeval lam N / MvPolynomial.aeval lam D) :=
      ⟨N, D, hND.symm, hDl, rfl⟩
    have hval : MvPolynomial.eval a E = MvPolynomial.eval lam N / MvPolynomial.eval lam D :=
      hv1.unique hv2
    rw [hval]
    exact div_ne_zero hNl hDl
  · -- the specialized equation is `Xⁿ + a₁Xⁿ⁻¹ + ⋯ + aₙ`
    have hc0 : c 0 = 1 := by
      have := hc 0 (Nat.zero_le _)
      rw [hφ.coeff_zero] at this
      exact this.unique (by simpa using HasValueAt.const (n := n) (1 : K) lam)
    convert hgrp using 1
    rw [Finset.sum_range_succ', Finset.sum_range, monicOfCoeffs, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ha]
      rw [Nat.sub_sub, add_comm 1 (i : ℕ)]
    · simp [hc0]

end IsMinimalBasis

end Noether
