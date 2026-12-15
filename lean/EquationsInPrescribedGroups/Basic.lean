import Mathlib

/-!
# The field `Ω(x₁, …, xₙ)` and the action of permutations on it

Noether works in the field `Ω(x₁, …, xₙ)` of rational functions in `n` indeterminates over a
"domain of rationality" (field) `Ω`, on which a permutation group `Γ ≤ Sₙ` acts by permuting the
indeterminates. The fixed field of `Γ` is what she calls *Lagrange's genus domain* `Ω(Ω_Γ)`.

## Main definitions

* `Noether.FunField K n` : the field `K(x₁, …, xₙ)`, i.e. `FractionRing (MvPolynomial (Fin n) K)`.
* `Noether.FunField.X i` : the indeterminate `xᵢ`.
* `Noether.FunField.permAut` : the action of `Equiv.Perm (Fin n)` by `K`-automorphisms,
  `π • xᵢ = x_{π i}`.
* `Noether.genusField Γ` : the fixed field of a subgroup `Γ ≤ Sₙ` ("Lagrange's genus domain").

## Main results

* `Noether.finrank_genusField` : Artin's theorem, `[K(x) : K(x)^Γ] = |Γ|`.
-/

noncomputable section

open MvPolynomial

namespace Noether

variable (K : Type*) [Field K] (n : ℕ)

/-- The field `K(x₁, …, xₙ)` of rational functions in `n` indeterminates over `K`. -/
abbrev FunField := FractionRing (MvPolynomial (Fin n) K)

namespace FunField

variable {K n}

/-- The indeterminate `xᵢ`, as an element of `K(x₁, …, xₙ)`. -/
def X (i : Fin n) : FunField K n := algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X i)

theorem algebraMap_injective :
    Function.Injective (algebraMap (MvPolynomial (Fin n) K) (FunField K n)) :=
  IsFractionRing.injective _ _

theorem X_injective : Function.Injective (X : Fin n → FunField K n) :=
  algebraMap_injective.comp (MvPolynomial.X_injective)

theorem X_ne_zero (i : Fin n) : (X i : FunField K n) ≠ 0 := by
  rw [X, Ne, map_eq_zero_iff _ algebraMap_injective]
  exact MvPolynomial.X_ne_zero i

/-- Evaluating the image of a polynomial in `K(x)` at the indeterminates gives it back. -/
@[simp]
theorem aeval_X (p : MvPolynomial (Fin n) K) :
    aeval (X : Fin n → FunField K n) p = algebraMap _ _ p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) (FunField K n)]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, X]

variable (K n)

/-- Permutations of the indeterminates act on polynomials by renaming variables. -/
def permPoly : Equiv.Perm (Fin n) →* (MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K) where
  toFun π := renameEquiv K π
  map_one' := by ext p; simp
  map_mul' π σ := by ext p; simp [rename_rename]

/-- The action of permutations of the indeterminates by `K`-automorphisms of `K(x₁, …, xₙ)`. -/
def permAut : Equiv.Perm (Fin n) →* (FunField K n ≃ₐ[K] FunField K n) :=
  (IsFractionRing.fieldEquivOfAlgEquivHom K (FunField K n)).comp (permPoly K n)

instance : MulSemiringAction (Equiv.Perm (Fin n)) (FunField K n) :=
  MulSemiringAction.compHom _ (permAut K n)

variable {K n}

theorem smul_def (π : Equiv.Perm (Fin n)) (r : FunField K n) : π • r = permAut K n π r := rfl

@[simp]
theorem smul_algebraMap (π : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) K) :
    π • (algebraMap _ (FunField K n) p) = algebraMap _ _ (rename π p) := by
  rw [smul_def, permAut, MonoidHom.comp_apply, IsFractionRing.fieldEquivOfAlgEquivHom_apply,
    IsFractionRing.fieldEquivOfAlgEquiv_algebraMap]
  rfl

@[simp]
theorem smul_X (π : Equiv.Perm (Fin n)) (i : Fin n) : π • (X i : FunField K n) = X (π i) := by
  simp [X]

theorem permAut_apply (π : Equiv.Perm (Fin n)) (r : FunField K n) :
    permAut K n π r = π • r := rfl

instance : SMulCommClass (Equiv.Perm (Fin n)) K (FunField K n) where
  smul_comm π c r := by simp only [smul_def, map_smul]

instance : FaithfulSMul (Equiv.Perm (Fin n)) (FunField K n) where
  eq_of_smul_eq_smul {π σ} h := by
    ext i
    have := h (X i)
    simp only [smul_X] at this
    exact congrArg _ (X_injective this)

end FunField

open FunField

variable {K n}

/-- **Lagrange's genus domain** `Ω(Ω_Γ)`: the field of rational functions in `x₁, …, xₙ` with
coefficients in `K` that are unchanged by every permutation in `Γ`. -/
def genusField (Γ : Subgroup (Equiv.Perm (Fin n))) : IntermediateField K (FunField K n) :=
  FixedPoints.intermediateField Γ

theorem mem_genusField {Γ : Subgroup (Equiv.Perm (Fin n))} {r : FunField K n} :
    r ∈ genusField (K := K) Γ ↔ ∀ π ∈ Γ, π • r = r := by
  simp [genusField]

/-- `Γ` is the Galois group of `K(x)` over the genus field `K(x)^Γ`
(no finiteness of `K(x)/K` is needed). -/
instance isGaloisGroup_genusField (Γ : Subgroup (Equiv.Perm (Fin n))) :
    IsGaloisGroup Γ (genusField (K := K) Γ) (FunField K n) where
  faithful := inferInstance
  commutes := ⟨fun π c r => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', IntermediateField.algebraMap_apply]
    congr 1
    exact (mem_genusField.1 c.2) π π.2⟩
  isInvariant := ⟨fun r hr => ⟨⟨r, mem_genusField.2 fun π hπ => hr ⟨π, hπ⟩⟩, rfl⟩⟩

/-- **Artin's theorem** for the genus field: `[K(x) : K(x)^Γ] = |Γ|`. -/
theorem finrank_genusField (Γ : Subgroup (Equiv.Perm (Fin n))) :
    Module.finrank (genusField (K := K) Γ) (FunField K n) = Nat.card Γ :=
  (IsGaloisGroup.card_eq_finrank Γ _ _).symm

instance (Γ : Subgroup (Equiv.Perm (Fin n))) :
    FiniteDimensional (genusField (K := K) Γ) (FunField K n) :=
  IsGaloisGroup.finiteDimensional Γ _ _

instance (Γ : Subgroup (Equiv.Perm (Fin n))) :
    IsGalois (genusField (K := K) Γ) (FunField K n) :=
  IsGaloisGroup.isGalois Γ _ _

/-- Every automorphism of `K(x)` over the genus field is induced by a permutation in `Γ`. -/
theorem exists_perm_of_algEquiv (Γ : Subgroup (Equiv.Perm (Fin n)))
    (σ : FunField K n ≃ₐ[genusField (K := K) Γ] FunField K n) :
    ∃ π ∈ Γ, ∀ r, σ r = π • r := by
  obtain ⟨π, rfl⟩ := (IsGaloisGroup.mulEquivAlgEquiv Γ (genusField (K := K) Γ)
    (FunField K n)).surjective σ
  exact ⟨π, π.2, fun r => rfl⟩

end Noether
