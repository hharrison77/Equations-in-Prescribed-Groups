import EquationsInPrescribedGroups.Basic

/-!
# Evaluating rational functions at points

Noether substitutes the roots `α` of an equation into the rational functions `φᵢ(x)` and the
parameter values `λ` into the `Fₖ(λ)`. A rational function need not be defined at a point; the
systems of values at which a denominator vanishes are the *singular* ones (§1, no. 3, (11)–(12)).

We use an intrinsic notion: `r ∈ K(x₁, …, xₙ)` **has value `v` at `a`** if it can be written as
`p/q` with polynomials `p, q` such that `q(a) ≠ 0` and `v = p(a)/q(a)`. The value is unique, and
the usual rules of computation hold where everything is defined. This replaces Noether's condition
`H₁(α)⋯Hₙ(α) ≠ 0`, which depends on a chosen way of writing the `Fₖ(φ(x))` without cancellation.
-/

noncomputable section

open MvPolynomial

namespace Noether

variable {K : Type*} [Field K] {n : ℕ} {A : Type*} [Field A] [Algebra K A]

/-- The rational function `r ∈ K(x₁, …, xₙ)` is defined at the point `a ∈ Aⁿ` with value `v`:
`r = p/q` for polynomials `p, q` with `q(a) ≠ 0` and `v = p(a)/q(a)`. -/
def HasValueAt (r : FunField K n) (a : Fin n → A) (v : A) : Prop :=
  ∃ p q : MvPolynomial (Fin n) K, r = algebraMap _ _ p / algebraMap _ _ q ∧ aeval a q ≠ 0 ∧
    v = aeval a p / aeval a q

namespace HasValueAt

variable {r s : FunField K n} {a : Fin n → A} {v w : A}

theorem algebraMap_poly (p : MvPolynomial (Fin n) K) (a : Fin n → A) :
    HasValueAt (algebraMap _ (FunField K n) p) a (aeval a p) :=
  ⟨p, 1, by simp, by simp, by simp⟩

theorem X (i : Fin n) (a : Fin n → A) : HasValueAt (FunField.X i : FunField K n) a (a i) := by
  simpa [FunField.X] using algebraMap_poly (K := K) (MvPolynomial.X i) a

theorem const (c : K) (a : Fin n → A) :
    HasValueAt (algebraMap K (FunField K n) c) a (algebraMap K A c) := by
  have := algebraMap_poly (MvPolynomial.C c) a
  rwa [aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at this

/-- The value of a rational function at a point is unique. -/
theorem unique (hv : HasValueAt r a v) (hw : HasValueAt r a w) : v = w := by
  obtain ⟨p, q, rfl, hq, rfl⟩ := hv
  obtain ⟨p', q', h, hq', rfl⟩ := hw
  have hq0 : q ≠ 0 := fun h => hq (by simp [h])
  have hq0' : q' ≠ 0 := fun h => hq' (by simp [h])
  have hinj := FunField.algebraMap_injective (K := K) (n := n)
  rw [div_eq_div_iff ((map_ne_zero_iff _ hinj).2 hq0) ((map_ne_zero_iff _ hinj).2 hq0'),
    ← map_mul, ← map_mul] at h
  have := congrArg (aeval a) (hinj h)
  rw [map_mul, map_mul] at this
  rw [div_eq_div_iff hq hq', this]

theorem add (hr : HasValueAt r a v) (hs : HasValueAt s a w) : HasValueAt (r + s) a (v + w) := by
  obtain ⟨p, q, rfl, hq, rfl⟩ := hr
  obtain ⟨p', q', rfl, hq', rfl⟩ := hs
  have hq0 : q ≠ 0 := fun h => hq (by simp [h])
  have hq0' : q' ≠ 0 := fun h => hq' (by simp [h])
  have hinj := FunField.algebraMap_injective (K := K) (n := n)
  refine ⟨p * q' + p' * q, q * q', ?_, by simp [hq, hq'], ?_⟩
  · rw [div_add_div _ _ ((map_ne_zero_iff _ hinj).2 hq0) ((map_ne_zero_iff _ hinj).2 hq0')]
    simp only [map_add, map_mul]; ring
  · rw [div_add_div _ _ hq hq']
    simp only [map_add, map_mul]; ring

theorem mul (hr : HasValueAt r a v) (hs : HasValueAt s a w) : HasValueAt (r * s) a (v * w) := by
  obtain ⟨p, q, rfl, hq, rfl⟩ := hr
  obtain ⟨p', q', rfl, hq', rfl⟩ := hs
  refine ⟨p * p', q * q', ?_, by simp [hq, hq'], ?_⟩
  · rw [div_mul_div_comm]; simp
  · rw [div_mul_div_comm]; simp

theorem neg (hr : HasValueAt r a v) : HasValueAt (-r) a (-v) := by
  obtain ⟨p, q, rfl, hq, rfl⟩ := hr
  exact ⟨-p, q, by simp [neg_div], hq, by simp [neg_div]⟩

theorem div (hr : HasValueAt r a v) (hs : HasValueAt s a w) (hw : w ≠ 0) :
    HasValueAt (r / s) a (v / w) := by
  obtain ⟨p, q, rfl, hq, rfl⟩ := hr
  obtain ⟨p', q', rfl, hq', rfl⟩ := hs
  have hp' : aeval a p' ≠ 0 := fun h => hw (by simp [h])
  refine ⟨p * q', q * p', ?_, by simp [hq, hp'], ?_⟩
  · rw [div_div_div_eq]; simp
  · rw [div_div_div_eq]; simp

theorem pow (hr : HasValueAt r a v) (k : ℕ) : HasValueAt (r ^ k) a (v ^ k) := by
  induction k with
  | zero => simpa using const (1 : K) a
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hr

/-- Substituting functions with known values into a polynomial. -/
theorem aeval {ψ : Fin n → FunField K n} {μ : Fin n → A} (h : ∀ i, HasValueAt (ψ i) a (μ i))
    (P : MvPolynomial (Fin n) K) : HasValueAt (MvPolynomial.aeval ψ P) a (MvPolynomial.aeval μ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using const c a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (h i)

/-- Values are compatible with extending the field in which the point lies. -/
theorem map_algebraMap {B : Type*} [Field B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (hr : HasValueAt r a v) : HasValueAt r (algebraMap A B ∘ a) (algebraMap A B v) := by
  obtain ⟨p, q, rfl, hq, rfl⟩ := hr
  refine ⟨p, q, rfl, ?_, ?_⟩
  · rw [MvPolynomial.aeval_algebraMap_apply]
    exact (map_ne_zero_iff _ (algebraMap A B).injective).2 hq
  · rw [MvPolynomial.aeval_algebraMap_apply, MvPolynomial.aeval_algebraMap_apply, map_div₀]

/-- Values are compatible with algebra maps applied to the point. -/
theorem algHom {B : Type*} [Field B] [Algebra K B] (f : A →ₐ[K] B) (hr : HasValueAt r a v) :
    HasValueAt r (f ∘ a) (f v) := by
  obtain ⟨p, q, rfl, hq, rfl⟩ := hr
  have hf : ∀ p : MvPolynomial (Fin n) K, MvPolynomial.aeval (f ∘ a) p = f (MvPolynomial.aeval a p) :=
    fun p => by rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  refine ⟨p, q, rfl, ?_, ?_⟩
  · rw [hf]
    exact (map_ne_zero_iff _ f.toRingHom.injective).2 hq
  · rw [hf, hf, map_div₀]

end HasValueAt

end Noether
