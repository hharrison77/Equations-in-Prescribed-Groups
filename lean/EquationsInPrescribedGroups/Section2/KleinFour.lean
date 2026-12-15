import EquationsInPrescribedGroups.Section2.Criterion

/-!
# The Klein four-group (§2)

Noether: "for the four-group such a rational-number basis can be chosen, namely
`φ₁ = σ₁, φ₂ = vw/u, φ₃ = wu/v, φ₄ = uv/w`, where
`u = x₁ + x₂ − x₃ − x₄, v = x₁ − x₂ + x₃ − x₄, w = x₁ − x₂ − x₃ + x₄`."

We prove this over any field of characteristic `≠ 2` (an assumption implicit in the paper, where
`Ω` is a number field). Indices are `0, 1, 2, 3`, and the four-group is
`V = {1, (01)(23), (02)(13), (03)(12)}`.

Proof: the `φᵢ` are `V`-invariant, since each element of `V` changes the sign of exactly two of
`u, v, w`. And `K(x) = K(φ)(u, v)` with `u² = φ₃φ₄`, `v² = φ₂φ₄` (and `w = φ₂u/v`), so
`[K(x) : K(φ)] ≤ 4 = |V|`.
-/

noncomputable section

open scoped Polynomial
open MvPolynomial (rename)
open scoped IntermediateField

namespace Noether

namespace KleinFour

variable {K : Type*} [Field K]

/-- The elements of the four-group. -/
def a : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
/-- The elements of the four-group. -/
def b : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
/-- The elements of the four-group. -/
def c : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

/-- The elements of the four-group, as a finset. -/
def elems : Finset (Equiv.Perm (Fin 4)) := {1, a, b, c}

/-- **The Klein four-group** `V ≤ S₄`. -/
def V : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := elems
  mul_mem' {x y} hx hy := by
    have key : ∀ x ∈ elems, ∀ y ∈ elems, x * y ∈ elems := by decide
    exact key x hx y hy
  one_mem' := by simp [elems]
  inv_mem' {x} hx := by
    have key : ∀ x ∈ elems, x⁻¹ ∈ elems := by decide
    exact key x hx

theorem mem_V {π : Equiv.Perm (Fin 4)} : π ∈ V ↔ π = 1 ∨ π = a ∨ π = b ∨ π = c := by
  change π ∈ (elems : Set _) ↔ _
  simp [elems]

theorem card_V : Nat.card V = 4 := by
  change Nat.card ((elems : Set (Equiv.Perm (Fin 4)))) = 4
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-- `u = x₀ + x₁ − x₂ − x₃` as a polynomial. -/
def uP : MvPolynomial (Fin 4) K := .X 0 + .X 1 - .X 2 - .X 3
/-- `v = x₀ − x₁ + x₂ − x₃` as a polynomial. -/
def vP : MvPolynomial (Fin 4) K := .X 0 - .X 1 + .X 2 - .X 3
/-- `w = x₀ − x₁ − x₂ + x₃` as a polynomial. -/
def wP : MvPolynomial (Fin 4) K := .X 0 - .X 1 - .X 2 + .X 3

/-- `u = x₀ + x₁ − x₂ − x₃`. -/
def u : FunField K 4 := algebraMap _ _ (uP (K := K))
/-- `v = x₀ − x₁ + x₂ − x₃`. -/
def v : FunField K 4 := algebraMap _ _ (vP (K := K))
/-- `w = x₀ − x₁ − x₂ + x₃`. -/
def w : FunField K 4 := algebraMap _ _ (wP (K := K))
/-- `σ₁ = x₀ + x₁ + x₂ + x₃`. -/
def s₁ : FunField K 4 := FunField.X 0 + FunField.X 1 + FunField.X 2 + FunField.X 3

/-- **Noether's basis for the four-group**: `σ₁, vw/u, wu/v, uv/w`. -/
def basis : Fin 4 → FunField K 4 := ![s₁, v * w / u, w * u / v, u * v / w]

theorem ne_zero_of_eval {p : MvPolynomial (Fin 4) K} (h : MvPolynomial.eval ![1, 0, 0, 0] p ≠ 0) :
    (algebraMap _ (FunField K 4) p) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ FunField.algebraMap_injective]
  rintro rfl
  simp at h

theorem u_ne_zero : (u : FunField K 4) ≠ 0 := ne_zero_of_eval (by simp [uP])
theorem v_ne_zero : (v : FunField K 4) ≠ 0 := ne_zero_of_eval (by simp [vP])
theorem w_ne_zero : (w : FunField K 4) ≠ 0 := ne_zero_of_eval (by simp [wP])

theorem a_apply : ∀ i, a i = ![1, 0, 3, 2] i := by decide
theorem b_apply : ∀ i, b i = ![2, 3, 0, 1] i := by decide
theorem c_apply : ∀ i, c i = ![3, 2, 1, 0] i := by decide

theorem smul_u_a : a • (u : FunField K 4) = u := by
  rw [u, FunField.smul_algebraMap]; congr 1; simp [uP, a_apply]; ring
theorem smul_v_a : a • (v : FunField K 4) = -v := by
  rw [v, FunField.smul_algebraMap, ← map_neg]; congr 1; simp [vP, a_apply]; ring
theorem smul_w_a : a • (w : FunField K 4) = -w := by
  rw [w, FunField.smul_algebraMap, ← map_neg]; congr 1; simp [wP, a_apply]; ring
theorem smul_u_b : b • (u : FunField K 4) = -u := by
  rw [u, FunField.smul_algebraMap, ← map_neg]; congr 1; simp [uP, b_apply]; ring
theorem smul_v_b : b • (v : FunField K 4) = v := by
  rw [v, FunField.smul_algebraMap]; congr 1; simp [vP, b_apply]; ring
theorem smul_w_b : b • (w : FunField K 4) = -w := by
  rw [w, FunField.smul_algebraMap, ← map_neg]; congr 1; simp [wP, b_apply]; ring
theorem smul_u_c : c • (u : FunField K 4) = -u := by
  rw [u, FunField.smul_algebraMap, ← map_neg]; congr 1; simp [uP, c_apply]; ring
theorem smul_v_c : c • (v : FunField K 4) = -v := by
  rw [v, FunField.smul_algebraMap, ← map_neg]; congr 1; simp [vP, c_apply]; ring
theorem smul_w_c : c • (w : FunField K 4) = w := by
  rw [w, FunField.smul_algebraMap]; congr 1; simp [wP, c_apply]; ring

theorem smul_s₁ (π : Equiv.Perm (Fin 4)) : π • (s₁ : FunField K 4) = s₁ := by
  have h : ∀ r : FunField K 4, r = FunField.X 0 + FunField.X 1 + FunField.X 2 + FunField.X 3 →
      π • r = r := by
    rintro r rfl
    simp only [smul_add, FunField.smul_X]
    have := Equiv.sum_comp π (fun i => (FunField.X i : FunField K 4))
    simpa [Fin.sum_univ_four, add_assoc] using this
  exact h _ rfl

/-- The `φᵢ` are invariant under the four-group. -/
theorem basis_mem_genusField (i : Fin 4) : basis i ∈ genusField (K := K) V := by
  rw [mem_genusField]
  intro π hπ
  have key : π • (s₁ : FunField K 4) = s₁ ∧ π • (v * w / u : FunField K 4) = v * w / u ∧
      π • (w * u / v : FunField K 4) = w * u / v ∧ π • (u * v / w : FunField K 4) = u * v / w := by
    rcases mem_V.1 hπ with rfl | rfl | rfl | rfl
    · simp
    all_goals
      refine ⟨smul_s₁ _, ?_, ?_, ?_⟩ <;>
      simp only [smul_div₀', smul_mul', smul_u_a, smul_v_a, smul_w_a, smul_u_b, smul_v_b,
        smul_w_b, smul_u_c, smul_v_c, smul_w_c] <;>
      ring
  fin_cases i
  exacts [key.1, key.2.1, key.2.2.1, key.2.2.2]

/-- `4 xᵢ` in terms of `σ₁, u, v, w`. -/
theorem X_eq (two_ne_zero : (2 : K) ≠ 0) :
    FunField.X 0 = (s₁ + u + v + w) / (4 : FunField K 4) ∧
    FunField.X 1 = (s₁ + u - v - w) / (4 : FunField K 4) ∧
    FunField.X 2 = (s₁ - u + v - w) / (4 : FunField K 4) ∧
    FunField.X 3 = (s₁ - u - v + w) / (4 : FunField K 4) := by
  have h4 : (4 : FunField K 4) ≠ 0 := by
    have : (4 : FunField K 4) = algebraMap K _ (2 * 2) := by
      rw [map_mul, map_ofNat]; norm_num
    rw [this, Ne, map_eq_zero_iff _ (algebraMap K (FunField K 4)).injective]
    exact mul_ne_zero two_ne_zero two_ne_zero
  simp only [s₁, u, v, w, uP, vP, wP, map_add, map_sub, FunField.X]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- A square root has degree at most two. -/
theorem finrank_adjoin_sq_le {F L : Type*} [Field F] [Field L] [Algebra F L] (x : L) (a : F)
    (h : x ^ 2 = algebraMap F L a) :
    IsIntegral F x ∧ Module.finrank F F⟮x⟯ ≤ 2 := by
  set p : F[X] := Polynomial.X ^ 2 - Polynomial.C a
  have hp : p.Monic := Polynomial.monic_X_pow_sub_C a two_ne_zero
  have hpx : Polynomial.aeval x p = 0 := by simp [p, h]
  have hint : IsIntegral F x := ⟨p, hp, by rw [← Polynomial.aeval_def]; exact hpx⟩
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F x hp.ne_zero hpx)
  simpa [p, Polynomial.natDegree_X_pow_sub_C] using this

/-- A root of a monic quadratic has degree at most two. -/
theorem finrank_adjoin_quadratic_le {F L : Type*} [Field F] [Field L] [Algebra F L] (x : L)
    (p q : F) (h : x ^ 2 - algebraMap F L p * x + algebraMap F L q = 0) :
    IsIntegral F x ∧ Module.finrank F F⟮x⟯ ≤ 2 := by
  set P : F[X] := Polynomial.X ^ 2 - Polynomial.C p * Polynomial.X + Polynomial.C q
  have hdeg : P.natDegree = 2 := by simp only [P]; compute_degree!
  have hP : P.Monic := by simp only [P]; monicity!
  have hPx : Polynomial.aeval x P = 0 := by simp [P, h]
  have hint : IsIntegral F x := ⟨P, hP, by rw [← Polynomial.aeval_def]; exact hPx⟩
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F x hP.ne_zero hPx)
  omega

/-- **Degree bound for the four-group.** Over any field `F` mapping to `K(x₀, …, x₃)` whose image
contains `K` and the four elements `σ₁, vw/u, wu/v, uv/w`, the function field has degree `≤ 4`:
it is generated by `u` and `v`, with `u² = (wu/v)(uv/w)` and `v² = (vw/u)(uv/w)`. -/
theorem finrank_le_four (two_ne_zero : (2 : K) ≠ 0) {F : Type*} [Field F]
    [Algebra F (FunField K 4)]
    (hK : ∀ k : K, ∃ f : F, algebraMap F (FunField K 4) f = algebraMap K _ k)
    (hb : ∀ i, ∃ f : F, algebraMap F (FunField K 4) f = basis (K := K) i) :
    FiniteDimensional F (FunField K 4) ∧ Module.finrank F (FunField K 4) ≤ 4 := by
  choose g hg using hb
  have hu := u_ne_zero (K := K)
  have hv := v_ne_zero (K := K)
  have hw := w_ne_zero (K := K)
  -- `u² = φ₃ φ₄` and `v² = φ₂ φ₄`
  have hu2 : u ^ 2 = algebraMap F (FunField K 4) (g 2 * g 3) := by
    rw [map_mul, hg, hg]
    simp [basis]
    field_simp
  have hv2 : v ^ 2 = algebraMap F (FunField K 4) (g 1 * g 3) := by
    rw [map_mul, hg, hg]
    simp [basis]
    field_simp
  obtain ⟨huint, hufin⟩ := finrank_adjoin_sq_le u _ hu2
  set E₁ := F⟮(u : FunField K 4)⟯
  have hv2' : v ^ 2 = algebraMap E₁ (FunField K 4) (algebraMap F E₁ (g 1 * g 3)) := by
    rw [hv2, ← IsScalarTower.algebraMap_apply]
  obtain ⟨hvint, hvfin⟩ := finrank_adjoin_sq_le (F := E₁) v _ hv2'
  -- `E₁(v) = K(x)`
  have htop : E₁⟮(v : FunField K 4)⟯ = ⊤ := by
    apply IntermediateField.toSubfield_injective
    rw [IntermediateField.top_toSubfield]
    have hE : ∀ f : F, algebraMap F (FunField K 4) f ∈ E₁⟮(v : FunField K 4)⟯ := by
      intro f
      rw [IsScalarTower.algebraMap_apply F E₁ (FunField K 4)]
      exact (E₁⟮(v : FunField K 4)⟯).algebraMap_mem _
    have hbE : ∀ i, basis (K := K) i ∈ E₁⟮(v : FunField K 4)⟯ := fun i => hg i ▸ hE _
    have huE : u ∈ E₁⟮(v : FunField K 4)⟯ :=
      (E₁⟮(v : FunField K 4)⟯).algebraMap_mem
        ⟨u, IntermediateField.mem_adjoin_simple_self F u⟩
    have hvE : v ∈ E₁⟮(v : FunField K 4)⟯ := IntermediateField.mem_adjoin_simple_self E₁ v
    have hwE : w ∈ E₁⟮(v : FunField K 4)⟯ := by
      have : w = basis (K := K) 1 * u / v := by simp [basis]; field_simp
      rw [this]
      exact div_mem (mul_mem (hbE 1) huE) hvE
    have hsE : s₁ ∈ E₁⟮(v : FunField K 4)⟯ := hbE 0
    have hKE : ∀ k : K, algebraMap K (FunField K 4) k ∈ E₁⟮(v : FunField K 4)⟯ := by
      intro k
      obtain ⟨f, hf⟩ := hK k
      exact hf ▸ hE f
    have h4E : (4 : FunField K 4) ∈ E₁⟮(v : FunField K 4)⟯ := by
      rw [← map_ofNat (algebraMap K (FunField K 4)) 4]
      exact hKE 4
    refine FunField.subfield_eq_top ?_ ?_
    · rintro _ ⟨k, rfl⟩
      exact hKE k
    · obtain ⟨h0, h1, h2, h3⟩ := X_eq (K := K) two_ne_zero
      intro i
      change FunField.X i ∈ E₁⟮(v : FunField K 4)⟯
      fin_cases i
      · rw [show ((⟨0, by omega⟩ : Fin 4)) = 0 from rfl, h0]
        exact div_mem (add_mem (add_mem (add_mem hsE huE) hvE) hwE) h4E
      · rw [show ((⟨1, by omega⟩ : Fin 4)) = 1 from rfl, h1]
        exact div_mem (sub_mem (sub_mem (add_mem hsE huE) hvE) hwE) h4E
      · rw [show ((⟨2, by omega⟩ : Fin 4)) = 2 from rfl, h2]
        exact div_mem (sub_mem (add_mem (sub_mem hsE huE) hvE) hwE) h4E
      · rw [show ((⟨3, by omega⟩ : Fin 4)) = 3 from rfl, h3]
        exact div_mem (add_mem (sub_mem (sub_mem hsE huE) hvE) hwE) h4E
  have hfd₁ : FiniteDimensional F E₁ := IntermediateField.adjoin.finiteDimensional huint
  have hfd₂ : FiniteDimensional E₁ (FunField K 4) := by
    have := IntermediateField.adjoin.finiteDimensional hvint
    rw [htop] at this
    exact (IntermediateField.topEquiv (F := E₁) (E := FunField K 4)).toLinearEquiv.finiteDimensional
  have hfin₂ : Module.finrank E₁ (FunField K 4) ≤ 2 := by
    rw [← IntermediateField.finrank_top', ← htop]; exact hvfin
  have : Module.Free F E₁ := Module.Free.of_divisionRing _ _
  have : Module.Free E₁ (FunField K 4) := Module.Free.of_divisionRing _ _
  refine ⟨FiniteDimensional.trans F E₁ _, ?_⟩
  rw [← Module.finrank_mul_finrank F E₁ (FunField K 4)]
  calc Module.finrank F E₁ * Module.finrank E₁ (FunField K 4) ≤ 2 * 2 :=
        Nat.mul_le_mul hufin hfin₂
    _ = 4 := rfl

/-- **The four-group has a rational minimal basis**: `σ₁, vw/u, wu/v, uv/w`
(characteristic `≠ 2`). -/
theorem isMinimalBasis (two_ne_zero : (2 : K) ≠ 0) : IsMinimalBasis V (basis (K := K)) := by
  set E := IntermediateField.adjoin K (Set.range (basis (K := K)))
  obtain ⟨hfd, hfin⟩ := finrank_le_four (F := E) two_ne_zero
    (fun k => ⟨⟨_, E.algebraMap_mem k⟩, rfl⟩)
    (fun i => ⟨⟨_, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩, rfl⟩)
  refine IsMinimalBasis.of_finrank_le basis_mem_genusField ?_
  rw [card_V]; exact hfin

end KleinFour

end Noether
