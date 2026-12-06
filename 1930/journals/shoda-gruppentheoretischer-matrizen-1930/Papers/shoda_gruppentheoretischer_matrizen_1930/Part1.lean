/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic

public section

namespace Papers.shoda_gruppentheoretischer_matrizen_1930

open scoped Matrix

/-!
# Group-Theoretic Proof of the Equivalence and Containment Theorems for Integer Matrices

Formalization of Kenjiro Shoda, *Gruppentheoretischer Beweis des Äquivalenz- und
Enthaltenseinsatzes in der Theorie der Matrizen mit ganzen Koeffizienten*,
Proc. Imp. Acad. Japan **6** (1930), 217–219.

We formalize:
1. Matrix containment (`P * A * Q = B`), mutual containment equivalence, and unimodular
   equivalence over `ℤ` (p. 217).
2. Determinantal divisors `d_k(A)` (gcd of all `k × k` minors), invariant factors /
   elementary divisors `e_k(A) = d_{k+1}(A) / d_k(A)`, and matrix rank (pp. 217–218).
3. Canonical Smith Normal Form over `ℤ` with divisibility chain `e_0 ∣ e_1 ∣ ⋯` (p. 218).
4. Frobenius's Equivalence Theorem (`A ~ B ↔ ∀ k, e_k(A) = e_k(B)`) and equivalence with
   unimodular equivalence (pp. 217–218).
5. Shoda's finitely generated abelian groups `RightGroup A = ℤ^n / Aᵀ ℤ^m` and
   `LeftGroup A = ℤ^m / A ℤ^n`, and his group-theoretic proof of Frobenius's Containment
   Theorem (`A ⊆ B ↔ rank B ≤ rank A ∧ ∀ k < rank B, e_k(A) ∣ e_k(B)`) (pp. 218–219).
6. Frobenius's Relative Containment and Relative Equivalence Theorems modulo an integer `d`
   via finite abelian groups `(ZMod d)^n / Aᵀ (ZMod d)^m` (p. 219).
-/

/-! ## Section 1: Basic Matrix Relations, Minors, and Invariant Factors (pp. 217–218) -/

/-- Matrix containment over `ℤ` (Shoda 1930, p. 217): `A` is contained in `B`
("`A` ist unter `B` enthalten") if there exist square integer matrices `P, Q`
such that `P * A * Q = B`. -/
@[expose, nolint defsWithUnderscore] def MatrixContained {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ (P : Matrix (Fin m) (Fin m) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ), P * A * Q = B

/-- Matrix equivalence over `ℤ` (Shoda 1930, p. 217): `A` and `B` are equivalent
("miteinander äquivalent") if each is contained in the other. -/
@[expose, nolint defsWithUnderscore] def MatrixEquiv {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  MatrixContained A B ∧ MatrixContained B A

/-- Unimodular matrix equivalence over `ℤ` (Shoda 1930, p. 218): there exist unimodular
integer matrices `P, Q` (i.e., `IsUnit P.det` and `IsUnit Q.det`) such that `P * A * Q = B`. -/
@[expose, nolint defsWithUnderscore] def MatrixUnimodularEquiv {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ (P : Matrix (Fin m) (Fin m) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ),
    IsUnit P.det ∧ IsUnit Q.det ∧ P * A * Q = B

/-- Rectangular `m × n` diagonal integer matrix with diagonal entries `d 0, d 1, ...`
(Shoda 1930, p. 218, normal form matrix `F`). -/
@[expose, nolint defsWithUnderscore] def diagRect (m n : ℕ) (d : ℕ → ℕ) :
    Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => if i.val = j.val then (d i.val : ℤ) else 0

/-- Diagonal entry of `diagRect`. -/
@[simp] public lemma diagRect_apply_same {m n : ℕ} (d : ℕ → ℕ) {i : Fin m} {j : Fin n}
    (hij : i.val = j.val) : diagRect m n d i j = (d i.val : ℤ) := by
  simp [diagRect, hij]

/-- Off-diagonal entry of `diagRect`. -/
@[simp] public lemma diagRect_apply_ne {m n : ℕ} (d : ℕ → ℕ) {i : Fin m} {j : Fin n}
    (hij : i.val ≠ j.val) : diagRect m n d i j = 0 := by
  simp [diagRect, hij]

/-- Block-diagonal `(m + 1) × (n + 1)` matrix with top-left entry `a` and bottom-right
block `C`, used in the inductive reduction to Smith Normal Form. -/
@[nolint defsWithUnderscore] def blockDiag1 {m n : ℕ} (a : ℤ) (C : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases a (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => C i' j') j) i

/-- The `k`-th determinantal divisor `d_k(A)` (Shoda 1930, pp. 217–218): the nonnegative
greatest common divisor of all `k × k` minors of `A`. For `k = 0`, `detDivisor A 0 = 1`;
for `k > min m n`, `detDivisor A k = 0`. -/
@[expose, nolint defsWithUnderscore] def detDivisor {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) : ℕ :=
  Finset.univ.gcd fun p : (Fin k → Fin m) × (Fin k → Fin n) =>
    (A.submatrix p.1 p.2).det.natAbs

/-- The `k`-th invariant factor / elementary divisor (0-indexed; corresponding to the
`(k + 1)`-st "Elementarteiler" in Shoda 1930, pp. 217–219), defined as
`d_{k+1}(A) / d_k(A)` when `d_k(A) ≠ 0`, and `0` otherwise. -/
@[expose, nolint defsWithUnderscore] def invariantFactor {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) : ℕ :=
  if detDivisor A k = 0 then 0 else detDivisor A (k + 1) / detDivisor A k

/-- The rank of an integer matrix `A` (Shoda 1930, p. 218): the number of nonzero
invariant factors among `0, ..., min m n - 1`. -/
@[expose, nolint defsWithUnderscore] def intMatrixRank {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  ((Finset.range (min m n)).filter fun k => invariantFactor A k ≠ 0).card

/-- Containment is reflexive. -/
public lemma matrixContained_refl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    MatrixContained A A :=
  ⟨1, 1, by simp⟩

/-- Containment is transitive. -/
public lemma matrixContained_trans {m n : ℕ} {A B C : Matrix (Fin m) (Fin n) ℤ}
    (hAB : MatrixContained A B) (hBC : MatrixContained B C) :
    MatrixContained A C := by
  rcases hAB with ⟨P₁, Q₁, rfl⟩
  rcases hBC with ⟨P₂, Q₂, rfl⟩
  exact ⟨P₂ * P₁, Q₁ * Q₂, by simp [Matrix.mul_assoc]⟩

/-- Containment is preserved by transposition (Shoda 1930, p. 218: WLOG `n ≥ m`). -/
public lemma matrixContained_transpose_iff {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} :
    MatrixContained Aᵀ Bᵀ ↔ MatrixContained A B := by
  constructor
  · rintro ⟨P, Q, h⟩
    refine ⟨Qᵀ, Pᵀ, ?_⟩
    have h' := congrArg Matrix.transpose h
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using h'
  · rintro ⟨P, Q, h⟩
    refine ⟨Qᵀ, Pᵀ, ?_⟩
    have h' := congrArg Matrix.transpose h
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using h'

/-- Unimodular equivalence is reflexive. -/
public lemma matrixUnimodularEquiv_refl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    MatrixUnimodularEquiv A A :=
  ⟨1, 1, by simp, by simp, by simp⟩

/-- Unimodular equivalence is symmetric. -/
public lemma matrixUnimodularEquiv_symm {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (h : MatrixUnimodularEquiv A B) : MatrixUnimodularEquiv B A := by
  rcases h with ⟨P, Q, hP, hQ, rfl⟩
  obtain ⟨uP, rfl⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr hP
  obtain ⟨uQ, rfl⟩ := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ
  refine ⟨uP⁻¹.val, uQ⁻¹.val, (Matrix.isUnit_iff_isUnit_det _).mp uP⁻¹.isUnit,
    (Matrix.isUnit_iff_isUnit_det _).mp uQ⁻¹.isUnit, ?_⟩
  simp [Matrix.mul_assoc]

/-- Unimodular equivalence is transitive. -/
public lemma matrixUnimodularEquiv_trans {m n : ℕ} {A B C : Matrix (Fin m) (Fin n) ℤ}
    (hAB : MatrixUnimodularEquiv A B) (hBC : MatrixUnimodularEquiv B C) :
    MatrixUnimodularEquiv A C := by
  rcases hAB with ⟨P₁, Q₁, hP₁, hQ₁, rfl⟩
  rcases hBC with ⟨P₂, Q₂, hP₂, hQ₂, rfl⟩
  refine ⟨P₂ * P₁, Q₁ * Q₂, ?_, ?_, by simp [Matrix.mul_assoc]⟩
  · rw [Matrix.det_mul]; exact hP₂.mul hP₁
  · rw [Matrix.det_mul]; exact hQ₁.mul hQ₂

/-- Unimodular equivalence implies mutual containment equivalence. -/
public lemma matrixEquiv_of_unimodularEquiv {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (h : MatrixUnimodularEquiv A B) : MatrixEquiv A B := by
  refine ⟨?_, ?_⟩
  · rcases h with ⟨P, Q, _, _, hEq⟩
    exact ⟨P, Q, hEq⟩
  · rcases matrixUnimodularEquiv_symm h with ⟨P, Q, _, _, hEq⟩
    exact ⟨P, Q, hEq⟩

/-! ## Section 2: Divisibility of Minors under `P * A * Q` (pp. 217–218) -/

/-- If `c` divides every `k × k` minor of `A`, then `c` divides every `k × k` minor of
`P * A` (Shoda 1930, pp. 217–218). -/
public lemma dvd_det_submatrix_mul_left {l m n k : ℕ} {c : ℤ}
    (P : Matrix (Fin l) (Fin m) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (hc : ∀ (f : Fin k → Fin m) (g : Fin k → Fin n), c ∣ (A.submatrix f g).det)
    (f : Fin k → Fin l) (g : Fin k → Fin n) :
    c ∣ ((P * A).submatrix f g).det := by
  have hdet : ((P * A).submatrix f g).det =
      ∑ p : Fin k → Fin m, (∏ i : Fin k, P (f i) (p i)) * (A.submatrix p g).det := by
    rw [Matrix.det_apply]
    have h1 : ∀ σ : Equiv.Perm (Fin k),
        ∏ i : Fin k, ((P * A).submatrix f g) (σ i) i =
        ∑ p : Fin k → Fin m,
          (∏ i : Fin k, P (f i) (p i)) * (∏ i : Fin k, (A.submatrix p g) (σ i) i) := by
      intro σ
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      rw [Fintype.prod_sum]
      let e : (Fin k → Fin m) ≃ (Fin k → Fin m) :=
        { toFun := fun p i => p (σ i)
          invFun := fun p i => p (σ.symm i)
          left_inv := fun p => funext fun i => by simp
          right_inv := fun p => funext fun i => by simp }
      refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
      simp only [e, Equiv.coe_fn_mk]
      rw [Finset.prod_mul_distrib, Equiv.prod_comp σ (fun i => P (f i) (p i))]
    simp_rw [h1, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, smul_eq_mul]
    ring
  rw [hdet]
  exact Finset.dvd_sum fun p _ => dvd_mul_of_dvd_right (hc p g) _

/-- If `c` divides every `k × k` minor of `A`, then `c` divides every `k × k` minor of
`P * A * Q` (Shoda 1930, pp. 217–218). -/
public lemma dvd_det_submatrix_mul_mul {l m n o k : ℕ} {c : ℤ}
    (P : Matrix (Fin l) (Fin m) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (Q : Matrix (Fin n) (Fin o) ℤ)
    (hc : ∀ (f : Fin k → Fin m) (g : Fin k → Fin n), c ∣ (A.submatrix f g).det)
    (f : Fin k → Fin l) (g : Fin k → Fin o) :
    c ∣ ((P * A * Q).submatrix f g).det := by
  have hPA : ∀ (f' : Fin k → Fin l) (g' : Fin k → Fin n), c ∣ ((P * A).submatrix f' g').det :=
    dvd_det_submatrix_mul_left P A hc
  have hPAt : ∀ (g' : Fin k → Fin n) (f' : Fin k → Fin l), c ∣ ((P * A)ᵀ.submatrix g' f').det := by
    intro g' f'
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
    exact hPA f' g'
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_mul]
  exact dvd_det_submatrix_mul_left Qᵀ (P * A)ᵀ hPAt g f

/-- Divisibility characterization of `detDivisor`: `c ∣ detDivisor A k` iff `(c : ℤ)`
divides every `k × k` minor of `A`. -/
public lemma dvd_detDivisor_iff {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (c : ℕ) :
    c ∣ detDivisor A k ↔
      ∀ (f : Fin k → Fin m) (g : Fin k → Fin n), (c : ℤ) ∣ (A.submatrix f g).det := by
  simp [detDivisor, Finset.dvd_gcd_iff, Int.ofNat_dvd_left]

/-- Shoda 1930, pp. 217–218: If `A` is contained in `B` (`P * A * Q = B`), then every
`k`-th determinantal divisor of `A` divides the `k`-th determinantal divisor of `B`. -/
public lemma detDivisor_dvd_of_contained {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (h : MatrixContained A B) (k : ℕ) :
    detDivisor A k ∣ detDivisor B k := by
  rcases h with ⟨P, Q, rfl⟩
  rw [dvd_detDivisor_iff]
  intro f g
  exact dvd_det_submatrix_mul_mul P A Q ((dvd_detDivisor_iff A (detDivisor A k)).mp dvd_rfl) f g

/-- Shoda 1930, p. 218: Equivalent integer matrices have the same determinantal divisors. -/
public lemma detDivisor_eq_of_equiv {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (h : MatrixEquiv A B) (k : ℕ) :
    detDivisor A k = detDivisor B k :=
  Nat.dvd_antisymm (detDivisor_dvd_of_contained h.1 k) (detDivisor_dvd_of_contained h.2 k)

/-- Shoda 1930, p. 218 (Necessity of Frobenius's Equivalence Theorem):
Equivalent integer matrices have the same invariant factors (elementary divisors). -/
public lemma invariantFactor_eq_of_equiv {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (h : MatrixEquiv A B) (k : ℕ) :
    invariantFactor A k = invariantFactor B k := by
  simp only [invariantFactor, detDivisor_eq_of_equiv h]

/-- Transposition preserves determinantal divisors. -/
public lemma detDivisor_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    detDivisor Aᵀ k = detDivisor A k := by
  apply Nat.dvd_antisymm
  · rw [dvd_detDivisor_iff]
    intro f g
    rw [← Matrix.det_transpose]
    exact (dvd_detDivisor_iff Aᵀ (detDivisor Aᵀ k)).mp dvd_rfl g f
  · rw [dvd_detDivisor_iff]
    intro f g
    rw [show Aᵀ.submatrix f g = (A.submatrix g f)ᵀ from rfl, Matrix.det_transpose]
    exact (dvd_detDivisor_iff A (detDivisor A k)).mp dvd_rfl g f

/-- Transposition preserves invariant factors. -/
public lemma invariantFactor_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    invariantFactor Aᵀ k = invariantFactor A k := by
  simp only [invariantFactor, detDivisor_transpose]

/-! ## Section 3: Smith Normal Form over `ℤ` (p. 218) -/

/-- Lifting a unimodular equivalence of `m × n` matrices to `(m + 1) × (n + 1)` block
matrices `blockDiag1 a C`. -/
public lemma blockDiag1_unimodularEquiv {m n : ℕ} (a : ℤ) {C D : Matrix (Fin m) (Fin n) ℤ}
    (h : MatrixUnimodularEquiv C D) :
    MatrixUnimodularEquiv (blockDiag1 a C) (blockDiag1 a D) := by
  have hdet : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ), (blockDiag1 1 M).det = M.det := by
    intro k M
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [blockDiag1, Matrix.submatrix]
    congr 1
  have hmul : ∀ {l m n : ℕ} (x y : ℤ) (A : Matrix (Fin l) (Fin m) ℤ)
      (B : Matrix (Fin m) (Fin n) ℤ),
      blockDiag1 x A * blockDiag1 y B = blockDiag1 (x * y) (A * B) := by
    intro l m n x y A B
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp [blockDiag1, Matrix.mul_apply, Fin.sum_univ_succ]
  rcases h with ⟨P, Q, hP, hQ, hPQ⟩
  refine ⟨blockDiag1 1 P, blockDiag1 1 Q, ?_, ?_, ?_⟩
  · rwa [hdet]
  · rwa [hdet]
  · rw [hmul, hmul, one_mul, mul_one, hPQ]

/-- For any nonzero `(m + 1) × (n + 1)` integer matrix `A`, there is a unimodularly
equivalent matrix `B` whose `(0, 0)` entry is positive and achieves the minimum
positive `natAbs` among all entries of all matrices unimodularly equivalent to `A`. -/
public lemma exists_min_pos_top_left {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (hA : A ≠ 0) :
    ∃ B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ,
      MatrixUnimodularEquiv A B ∧ 0 < B 0 0 ∧
      ∀ (B' : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ),
        MatrixUnimodularEquiv A B' →
        ∀ i j, B' i j ≠ 0 → (B 0 0).natAbs ≤ (B' i j).natAbs := by
  classical
  let Pset : ℕ → Prop := fun k =>
    0 < k ∧ ∃ B', MatrixUnimodularEquiv A B' ∧ ∃ i j, (B' i j).natAbs = k
  have hEx : ∃ k, Pset k := by
    have hne : ∃ i j, A i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hA (Matrix.ext fun i j => h i j)
    rcases hne with ⟨i, j, hij⟩
    exact ⟨(A i j).natAbs, Int.natAbs_pos.mpr hij, A, matrixUnimodularEquiv_refl A, i, j, rfl⟩
  let k := Nat.find hEx
  have hk : Pset k := Nat.find_spec hEx
  rcases hk with ⟨hk_pos, B₀, hB₀, i₀, j₀, hij₀⟩
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).submatrix σ id
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).submatrix id τ
  let s : ℤ := if 0 < B₀ i₀ j₀ then 1 else -1
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.diagonal fun r => if r = 0 then s else 1
  have hP : IsUnit P.det := by
    rw [Matrix.det_permute, Matrix.det_one, mul_one]
    simp only [Int.cast_id]
    exact Units.isUnit _
  have hQ : IsUnit Q.det := by
    rw [← Matrix.det_transpose]
    have hQt : Qᵀ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).submatrix τ id := by
      ext r c
      simp [Q, Matrix.one_apply, eq_comm]
    rw [hQt, Matrix.det_permute, Matrix.det_one, mul_one]
    simp only [Int.cast_id]
    exact Units.isUnit _
  have hD : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, s]
    split_ifs
    · exact isUnit_one
    · exact isUnit_one.neg
  let B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ := (D * P) * B₀ * Q
  have hPB : ∀ r c, (P * B₀) r c = B₀ (σ r) c := by
    intro r c
    simp [P, Matrix.mul_apply, Matrix.one_apply]
  have hPBQ : ∀ r c, (P * B₀ * Q) r c = B₀ (σ r) (τ c) := by
    intro r c
    simp [Q, Matrix.mul_apply, Matrix.one_apply, hPB]
  have hB00 : B 0 0 = s * B₀ i₀ j₀ := by
    have hassoc : B = D * (P * B₀ * Q) := by simp [B, Matrix.mul_assoc]
    rw [hassoc, Matrix.diagonal_mul]
    simp [hPBQ, σ, τ]
  have hB00_pos : 0 < B 0 0 := by
    rw [hB00]
    have hne0 : B₀ i₀ j₀ ≠ 0 := by omega
    simp only [s]
    split_ifs <;> omega
  have hB00_abs : (B 0 0).natAbs = k := by
    rw [hB00]
    simp only [s]
    split_ifs <;> omega
  refine ⟨B, ?_, hB00_pos, ?_⟩
  · exact matrixUnimodularEquiv_trans hB₀
      ⟨D * P, Q, by rw [Matrix.det_mul]; exact hD.mul hP, hQ, rfl⟩
  · intro B' hB' i j hij
    rw [hB00_abs]
    exact Nat.find_min' hEx ⟨Int.natAbs_pos.mpr hij, B', hB', i, j, rfl⟩

/-- If `B 0 0 > 0` achieves the minimum positive `natAbs` over its unimodular equivalence
class, then `B 0 0` divides every entry of column `0` and row `0`. -/
public lemma top_left_dvd_row_col_of_min {m n : ℕ}
    (B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ) (hpos : 0 < B 0 0)
    (hmin : ∀ (B' : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ),
      MatrixUnimodularEquiv B B' →
      ∀ i j, B' i j ≠ 0 → (B 0 0).natAbs ≤ (B' i j).natAbs) :
    (∀ i, B 0 0 ∣ B i 0) ∧ (∀ j, B 0 0 ∣ B 0 j) := by
  constructor
  · intro i
    by_cases hi : i = 0
    · subst hi; exact dvd_refl _
    · rw [Int.dvd_iff_emod_eq_zero]
      by_contra hrem
      let q : ℤ := -(B i 0 / B 0 0)
      let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.transvection i 0 q
      have hEquiv : MatrixUnimodularEquiv B (P * B) :=
        ⟨P, 1, by simp [P, Matrix.det_transvection_of_ne i 0 hi q], by simp, by simp⟩
      have hentry : (P * B) i 0 = B i 0 % B 0 0 := by
        have h1 : (P * B) i 0 = B i 0 + q * B 0 0 := by
          dsimp only [P, Matrix.transvection]
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
          simp [Matrix.single_apply]
        have h2 := Int.mul_ediv_add_emod (B i 0) (B 0 0)
        dsimp only [q] at h1
        linarith
      have hle := hmin (P * B) hEquiv i 0 (by rw [hentry]; exact hrem)
      rw [hentry] at hle
      have h0 : 0 ≤ B i 0 % B 0 0 := Int.emod_nonneg _ (ne_of_gt hpos)
      have hlt : B i 0 % B 0 0 < B 0 0 := Int.emod_lt_of_pos _ hpos
      omega
  · intro j
    by_cases hj : j = 0
    · subst hj; exact dvd_refl _
    · rw [Int.dvd_iff_emod_eq_zero]
      by_contra hrem
      let q : ℤ := -(B 0 j / B 0 0)
      let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.transvection 0 j q
      have hEquiv : MatrixUnimodularEquiv B (B * Q) :=
        ⟨1, Q, by simp, by simp [Q, Matrix.det_transvection_of_ne 0 j (Ne.symm hj) q], by simp⟩
      have hentry : (B * Q) 0 j = B 0 j % B 0 0 := by
        have h1 : (B * Q) 0 j = B 0 j + B 0 0 * q := by
          dsimp only [Q, Matrix.transvection]
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
          simp [Matrix.single_apply]
        have h2 := Int.mul_ediv_add_emod (B 0 j) (B 0 0)
        dsimp only [q] at h1
        linarith
      have hle := hmin (B * Q) hEquiv 0 j (by rw [hentry]; exact hrem)
      rw [hentry] at hle
      have h0 : 0 ≤ B 0 j % B 0 0 := Int.emod_nonneg _ (ne_of_gt hpos)
      have hlt : B 0 j % B 0 0 < B 0 0 := Int.emod_lt_of_pos _ hpos
      omega

/-- If `B 0 0` divides every entry of column `0` and row `0`, then `B` is unimodularly
equivalent to `blockDiag1 (B 0 0) C` for some `m × n` matrix `C`. -/
public lemma clear_row_col_of_dvd {m n : ℕ} (B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (hcol : ∀ i, B 0 0 ∣ B i 0) (hrow : ∀ j, B 0 0 ∣ B 0 j) :
    ∃ C : Matrix (Fin m) (Fin n) ℤ, MatrixUnimodularEquiv B (blockDiag1 (B 0 0) C) := by
  choose c hc using hcol
  choose r hr using hrow
  have h0s : ∀ {k} (x : Fin k), (0 : Fin (k + 1)) ≠ x.succ := fun x => (Fin.succ_ne_zero x).symm
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j => if i = j then 1 else if j = 0 then -c i else 0
  let P' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j => if i = j then 1 else if i = 0 then -r j else 0
  let Q' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j => if i = j then 1 else if i = 0 then r j else 0
  have hPP' : P * P' = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.one_apply, P, P', Matrix.of_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun k' => ?_) k <;>
      simp [Fin.succ_ne_zero, h0s, Fin.succ_inj]
  have hQQ' : Q * Q' = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.one_apply, Q, Q', Matrix.of_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun k' => ?_) k <;>
      simp [Fin.succ_ne_zero, h0s, Fin.succ_inj]
  have hP : IsUnit P.det := by
    refine isUnit_iff_exists_inv.mpr ⟨P'.det, ?_⟩
    rw [← Matrix.det_mul, hPP', Matrix.det_one]
  have hQ : IsUnit Q.det := by
    refine isUnit_iff_exists_inv.mpr ⟨Q'.det, ?_⟩
    rw [← Matrix.det_mul, hQQ', Matrix.det_one]
  refine ⟨Matrix.of fun i j => (P * B * Q) i.succ j.succ, P, Q, hP, hQ, ?_⟩
  have hPB0 : ∀ j, (P * B) 0 j = B 0 j := by
    intro j
    simp [Matrix.mul_apply, P, Fin.sum_univ_succ, Fin.succ_ne_zero, h0s]
  have hPBs : ∀ (i' : Fin m) j, (P * B) i'.succ j = -c i'.succ * B 0 j + B i'.succ j := by
    intro i' j
    simp [Matrix.mul_apply, P, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj]
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [blockDiag1, Matrix.mul_apply, Q, Fin.sum_univ_succ, Fin.succ_ne_zero, hPB0]
  · simp only [Matrix.mul_apply, hPB0, Matrix.of_apply, mul_ite, mul_one, mul_neg, mul_zero,
      Fin.sum_univ_succ, h0s, ↓reduceIte, Fin.succ_inj, Fin.succ_ne_zero, Finset.sum_ite_eq',
      Finset.mem_univ, blockDiag1, Fin.cases_succ, Fin.cases_zero, Q]
    rw [hr j'.succ]
    ring
  · simp only [Matrix.mul_apply, hPBs, neg_mul, Matrix.of_apply, mul_ite, mul_one, mul_neg,
      mul_zero, Fin.sum_univ_succ, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const_zero, add_zero,
      blockDiag1, Fin.succ_inj, Finset.sum_ite_eq', Finset.mem_univ, Fin.cases_zero,
      Fin.cases_succ, Q]
    rw [hc i'.succ]
    ring
  · rfl

/-- One inductive step of Smith Normal Form: any nonzero `(m + 1) × (n + 1)` integer matrix
is unimodularly equivalent to `blockDiag1 (a : ℤ) C` with `a > 0` dividing every entry
of `C`. -/
public lemma exists_blockDiag1_step {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (hA : A ≠ 0) :
    ∃ (a : ℕ) (C : Matrix (Fin m) (Fin n) ℤ),
      0 < a ∧ (∀ i j, (a : ℤ) ∣ C i j) ∧
      MatrixUnimodularEquiv A (blockDiag1 (a : ℤ) C) := by
  rcases exists_min_pos_top_left A hA with ⟨B, hAB, hpos, hmin⟩
  have hminB : ∀ B', MatrixUnimodularEquiv B B' →
      ∀ i j, B' i j ≠ 0 → (B 0 0).natAbs ≤ (B' i j).natAbs :=
    fun B' hBB' => hmin B' (matrixUnimodularEquiv_trans hAB hBB')
  obtain ⟨hcol, hrow⟩ := top_left_dvd_row_col_of_min B hpos hminB
  obtain ⟨C, hBC⟩ := clear_row_col_of_dvd B hcol hrow
  have ha : ((B 0 0).natAbs : ℤ) = B 0 0 := Int.natAbs_of_nonneg hpos.le
  refine ⟨(B 0 0).natAbs, C, by omega, ?_, ?_⟩
  · intro i j
    rw [ha]
    let D := blockDiag1 (B 0 0) C
    let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.transvection 0 i.succ 1
    have hPdet : IsUnit P.det := by
      rw [Matrix.det_transvection_of_ne 0 i.succ (Fin.succ_ne_zero i).symm 1]
      exact isUnit_one
    have hDD' : MatrixUnimodularEquiv D (P * D) :=
      ⟨P, 1, hPdet, by simp, by simp⟩
    have hAD' : MatrixUnimodularEquiv A (P * D) :=
      matrixUnimodularEquiv_trans hAB (matrixUnimodularEquiv_trans hBC hDD')
    have hPD_row0 : ∀ k, (P * D) 0 k = D 0 k + D i.succ k := by
      intro k
      rw [Matrix.transvection_mul_apply_same]
      simp
    have hPD00 : (P * D) 0 0 = B 0 0 := by
      rw [hPD_row0]
      simp [D, blockDiag1]
    have hPD0j : (P * D) 0 j.succ = C i j := by
      rw [hPD_row0]
      simp [D, blockDiag1]
    have hminD' : ∀ B', MatrixUnimodularEquiv (P * D) B' →
        ∀ i' j', B' i' j' ≠ 0 → ((P * D) 0 0).natAbs ≤ (B' i' j').natAbs := by
      intro B' hB'
      rw [hPD00]
      exact hmin B' (matrixUnimodularEquiv_trans hAD' hB')
    have hposD' : 0 < (P * D) 0 0 := by rw [hPD00]; exact hpos
    have hdvd := (top_left_dvd_row_col_of_min (P * D) hposD' hminD').2 j.succ
    rwa [hPD00, hPD0j] at hdvd
  · rw [ha]
    exact matrixUnimodularEquiv_trans hAB hBC

/-- Existence of Smith Normal Form over `ℤ` (Shoda 1930, p. 218):
every `m × n` integer matrix is unimodularly equivalent to a diagonal matrix
`diagRect m n d` where `d 0 ∣ d 1 ∣ ⋯` and `d i = 0` for `i ≥ min m n`. -/
public lemma exists_smith_normal_form {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ d : ℕ → ℕ,
      (∀ i j, i ≤ j → d i ∣ d j) ∧
      (∀ i, min m n ≤ i → d i = 0) ∧
      MatrixUnimodularEquiv A (diagRect m n d) := by
  induction m generalizing n with
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, ?_⟩
    have hEq : A = diagRect 0 n (fun _ => 0) := by
      ext i
      exact i.elim0
    rw [hEq]
    exact matrixUnimodularEquiv_refl _
  | succ m ih =>
    cases n with
    | zero =>
      refine ⟨fun _ => 0, by simp, by simp, ?_⟩
      have hEq : A = diagRect (m + 1) 0 (fun _ => 0) := by
        ext i j
        exact j.elim0
      rw [hEq]
      exact matrixUnimodularEquiv_refl _
    | succ n =>
      by_cases hA : A = 0
      · refine ⟨fun _ => 0, by simp, by simp, ?_⟩
        have hEq : A = diagRect (m + 1) (n + 1) (fun _ => 0) := by
          rw [hA]
          ext i j
          simp [diagRect]
        rw [hEq]
        exact matrixUnimodularEquiv_refl _
      · rcases exists_blockDiag1_step A hA with ⟨a, C, _, ha_dvd, hAC⟩
        rcases ih C with ⟨d', hd'_dvd, hd'_zero, hCd'⟩
        let d : ℕ → ℕ := fun i =>
          match i with
          | 0 => a
          | k + 1 => d' k
        have ha_d'0 : a ∣ d' 0 := by
          by_cases hmn : m = 0 ∨ n = 0
          · have h0 : d' 0 = 0 := hd'_zero 0 (by omega)
            rw [h0]
            exact dvd_zero a
          · push Not at hmn
            rcases hCd' with ⟨P, Q, _, _, hPCQ⟩
            have hEntry : (a : ℤ) ∣ (P * C * Q) ⟨0, Nat.pos_of_ne_zero hmn.1⟩
                ⟨0, Nat.pos_of_ne_zero hmn.2⟩ := by
              rw [Matrix.mul_apply]
              refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
              rw [Matrix.mul_apply]
              exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (ha_dvd l k) _
            rw [hPCQ] at hEntry
            simpa [diagRect] using Int.ofNat_dvd.mp hEntry
        refine ⟨d, ?_, ?_, ?_⟩
        · intro i j hij
          cases i with
          | zero =>
            cases j with
            | zero => exact dvd_refl a
            | succ j => exact dvd_trans ha_d'0 (hd'_dvd 0 j (Nat.zero_le j))
          | succ i =>
            cases j with
            | zero => omega
            | succ j => exact hd'_dvd i j (by omega)
        · intro i hi
          cases i with
          | zero => omega
          | succ k => exact hd'_zero k (by omega)
        · have hEq : blockDiag1 (a : ℤ) (diagRect m n d') = diagRect (m + 1) (n + 1) d := by
            ext i j
            refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
            · simp [blockDiag1, diagRect, d]
            · simp [blockDiag1, diagRect]
            · simp [blockDiag1, diagRect]
            · simp [blockDiag1, diagRect, d]
          rw [← hEq]
          exact matrixUnimodularEquiv_trans hAC (blockDiag1_unimodularEquiv (a : ℤ) hCd')

/-- For a divisibility chain `d : ℕ → ℕ` and any injective `f : Fin k → ℕ`, the initial
product `∏ i : Fin k, d i` divides `∏ i : Fin k, d (f i)`. -/
public lemma prod_dvd_prod_of_monotone_dvd {k : ℕ} {d : ℕ → ℕ}
    (hdvd : ∀ i j, i ≤ j → d i ∣ d j) {f : Fin k → ℕ} (hf : Function.Injective f) :
    (∏ i : Fin k, d i.val) ∣ ∏ i : Fin k, d (f i) := by
  let S : Finset ℕ := Finset.univ.image f
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let g : Fin k ↪o ℕ := S.orderEmbOfFin hcard
  have hle_nat : ∀ n (hn : n < k), n ≤ g ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 : n ≤ g ⟨n, by omega⟩ := ih (by omega)
      have h2 : g ⟨n, by omega⟩ < g ⟨n + 1, hn⟩ := g.strictMono (by simp)
      omega
  have hle : ∀ i : Fin k, i.val ≤ g i := fun ⟨n, hn⟩ => hle_nat n hn
  have hprod_eq : (∏ i : Fin k, d (g i)) = ∏ i : Fin k, d (f i) := by
    have himg : Finset.univ.image g = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      simpa only [g, Set.mem_range, Finset.mem_coe] using
        Set.ext_iff.mp (Finset.range_orderEmbOfFin S hcard) x
    calc
      (∏ i : Fin k, d (g i)) = ∏ x ∈ Finset.univ.image g, d x :=
        (Finset.prod_image fun a _ b _ h => g.injective h).symm
      _ = ∏ x ∈ S, d x := by rw [himg]
      _ = ∏ i : Fin k, d (f i) :=
        Finset.prod_image fun a _ b _ h => hf h
  rw [← hprod_eq]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hdvd _ _ (hle i)

/-- For a diagonal Smith Normal Form matrix `diagRect m n d` with divisibility chain `d`
vanishing beyond `min m n`, the `k`-th determinantal divisor is `∏ i : Fin k, d i`. -/
public lemma detDivisor_diagRect {m n : ℕ} {d : ℕ → ℕ}
    (hdvd : ∀ i j, i ≤ j → d i ∣ d j) (hzero : ∀ i, min m n ≤ i → d i = 0) (k : ℕ) :
    detDivisor (diagRect m n d) k = ∏ i : Fin k, d i.val := by
  apply Nat.dvd_antisymm
  · by_cases hk : k ≤ min m n
    · let f : Fin k → Fin m := fun i => ⟨i.val,
        lt_of_lt_of_le i.isLt (le_trans hk (min_le_left m n))⟩
      let g : Fin k → Fin n := fun i => ⟨i.val,
          lt_of_lt_of_le i.isLt (le_trans hk (min_le_right m n))⟩
      have hsub : (diagRect m n d).submatrix f g
          = Matrix.diagonal (fun i : Fin k => (d i.val : ℤ)) := by
        ext i j
        simp [diagRect, Matrix.diagonal, f, g, Fin.ext_iff]
      have hdvd_mem : detDivisor (diagRect m n d) k ∣
          (((diagRect m n d).submatrix f g).det).natAbs :=
        Finset.gcd_dvd (Finset.mem_univ (f, g))
      rw [hsub, Matrix.det_diagonal, ← Nat.cast_prod, Int.natAbs_natCast] at hdvd_mem
      exact hdvd_mem
    · push Not at hk
      have hprod : ∏ i : Fin k, d i.val = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨min m n, hk⟩ : Fin k)) (hzero _ le_rfl)
      rw [hprod]
      exact dvd_zero _
  · refine Finset.dvd_gcd fun p _ => ?_
    rcases p with ⟨f, g⟩
    by_cases hf : Function.Injective f
    · rw [← Int.natCast_dvd]
      rw [Matrix.det_apply]
      refine Finset.dvd_sum fun σ _ => ?_
      rw [Units.smul_def, smul_eq_mul]
      apply dvd_mul_of_dvd_right
      by_cases hfg : ∀ i : Fin k, (f (σ i)).val = (g i).val
      · have hprod_eq : ∏ i : Fin k, ((diagRect m n d).submatrix f g) (σ i) i =
            ((∏ i : Fin k, d (f (σ i)).val : ℕ) : ℤ) := by
          rw [Nat.cast_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [diagRect, hfg i]
        rw [hprod_eq, Int.natCast_dvd_natCast]
        exact prod_dvd_prod_of_monotone_dvd hdvd
          (Fin.val_injective.comp (hf.comp σ.injective))
      · push Not at hfg
        rcases hfg with ⟨i, hi⟩
        have hzero_prod : ∏ j : Fin k, ((diagRect m n d).submatrix f g) (σ j) j = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [diagRect, hi])
        rw [hzero_prod]
        exact dvd_zero _
    · rw [Function.Injective] at hf
      push Not at hf
      rcases hf with ⟨i, j, hij, hne⟩
      have hdet : ((diagRect m n d).submatrix f g).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by ext l; simp [hij])
      rw [hdet, Int.natAbs_zero]
      exact dvd_zero _

/-- For a diagonal Smith Normal Form matrix `diagRect m n d` with divisibility chain `d`
vanishing beyond `min m n`, the `k`-th invariant factor is `d k`. -/
public lemma invariantFactor_diagRect {m n : ℕ} {d : ℕ → ℕ}
    (hdvd : ∀ i j, i ≤ j → d i ∣ d j) (hzero : ∀ i, min m n ≤ i → d i = 0) (k : ℕ) :
    invariantFactor (diagRect m n d) k = d k := by
  simp only [invariantFactor, detDivisor_diagRect hdvd hzero]
  split_ifs with h
  · rw [Finset.prod_eq_zero_iff] at h
    rcases h with ⟨i, -, hi⟩
    have hd : d i.val ∣ d k := hdvd i.val k (le_of_lt i.isLt)
    rw [hi, zero_dvd_iff] at hd
    exact hd.symm
  · rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    exact Nat.mul_div_cancel_left (d k) (Nat.pos_of_ne_zero h)

/-- Canonical Smith Normal Form Theorem (Shoda 1930, p. 218):
every integer matrix `A` is unimodularly equivalent to `diagRect m n (invariantFactor A)`. -/
public theorem smith_normal_form_canonical {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    MatrixUnimodularEquiv A (diagRect m n (invariantFactor A)) := by
  rcases exists_smith_normal_form A with ⟨d, hdvd, hzero, hEquiv⟩
  have hInv : invariantFactor A = d := by
    funext k
    rw [invariantFactor_eq_of_equiv (matrixEquiv_of_unimodularEquiv hEquiv) k]
    exact invariantFactor_diagRect hdvd hzero k
  rwa [hInv]

/-- The invariant factors of any integer matrix form a divisibility chain
`e_0 ∣ e_1 ∣ ⋯` (Shoda 1930, p. 218). -/
public lemma invariantFactor_dvd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) {i j : ℕ}
    (hij : i ≤ j) : invariantFactor A i ∣ invariantFactor A j := by
  rcases exists_smith_normal_form A with ⟨d, hdvd, hzero, hEquiv⟩
  have hInv : ∀ k, invariantFactor A k = d k := fun k => by
    rw [invariantFactor_eq_of_equiv (matrixEquiv_of_unimodularEquiv hEquiv) k]
    exact invariantFactor_diagRect hdvd hzero k
  rw [hInv i, hInv j]
  exact hdvd i j hij

/-- The invariant factors of an `m × n` matrix vanish for indices `≥ min m n`. -/
public lemma invariantFactor_eq_zero_of_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {k : ℕ} (hk : min m n ≤ k) : invariantFactor A k = 0 := by
  rcases exists_smith_normal_form A with ⟨d, hdvd, hzero, hEquiv⟩
  rw [invariantFactor_eq_of_equiv (matrixEquiv_of_unimodularEquiv hEquiv) k]
  rw [invariantFactor_diagRect hdvd hzero k]
  exact hzero k hk

/-- `invariantFactor A k ≠ 0` iff `k < intMatrixRank A`. -/
public lemma invariantFactor_ne_zero_iff_lt_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (k : ℕ) : invariantFactor A k ≠ 0 ↔ k < intMatrixRank A := by
  constructor
  · intro hk
    have hk_lt : k < min m n := by
      by_contra h
      exact hk (invariantFactor_eq_zero_of_ge A (not_lt.mp h))
    have hsub : Finset.range (k + 1) ⊆
        (Finset.range (min m n)).filter fun i => invariantFactor A i ≠ 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      intro h0
      have hdvd := invariantFactor_dvd A (show i ≤ k by omega)
      rw [h0, zero_dvd_iff] at hdvd
      exact hk hdvd
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact hcard
  · intro hk
    by_contra h0
    have hsub : ((Finset.range (min m n)).filter fun i => invariantFactor A i ≠ 0) ⊆
        Finset.range k := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_range]
      by_contra hge
      have hdvd := invariantFactor_dvd A (not_lt.mp hge)
      rw [h0, zero_dvd_iff] at hdvd
      exact hi.2 hdvd
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    change intMatrixRank A ≤ k at hcard
    omega

/-- The `k`-th determinantal divisor equals the product of the first `k` invariant factors
(Shoda 1930, pp. 217–218). -/
public lemma detDivisor_eq_prod_invariantFactor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (k : ℕ) : detDivisor A k = ∏ i : Fin k, invariantFactor A i.val := by
  have hEq := detDivisor_eq_of_equiv
    (matrixEquiv_of_unimodularEquiv (smith_normal_form_canonical A)) k
  rw [hEq]
  exact detDivisor_diagRect (fun _ _ hij => invariantFactor_dvd A hij)
    (fun _ hi => invariantFactor_eq_zero_of_ge A hi) k

/-- Successive determinantal divisors satisfy `detDivisor A k ∣ detDivisor A (k + 1)`
(so the division in `invariantFactor A k` is exact). -/
public lemma detDivisor_dvd_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) :
    detDivisor A k ∣ detDivisor A (k + 1) := by
  rw [detDivisor_eq_prod_invariantFactor A k, detDivisor_eq_prod_invariantFactor A (k + 1),
    Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  exact dvd_mul_right _ _

/-- `detDivisor A k ≠ 0` iff `k ≤ intMatrixRank A`. -/
public lemma detDivisor_ne_zero_iff_le_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (k : ℕ) : detDivisor A k ≠ 0 ↔ k ≤ intMatrixRank A := by
  rw [detDivisor_eq_prod_invariantFactor A k, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, invariantFactor_ne_zero_iff_lt_rank]
  exact ⟨fun h => by_contra fun hlt => (lt_irrefl _) (h ⟨intMatrixRank A, Nat.lt_of_not_le hlt⟩),
    fun hk i => lt_of_lt_of_le i.isLt hk⟩

/-! ## Section 4: Frobenius's Equivalence Theorem (pp. 217–218) -/

/-- Frobenius's Equivalence Theorem (Shoda 1930, pp. 217–218):
Two `m × n` integer matrices are equivalent (mutually contained) if and only if
they have the same elementary divisors (invariant factors). -/
public theorem frobenius_equivalence_theorem {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    MatrixEquiv A B ↔ ∀ k, invariantFactor A k = invariantFactor B k := by
  constructor
  · exact invariantFactor_eq_of_equiv
  · intro h
    have hEq : invariantFactor A = invariantFactor B := funext h
    have hU : MatrixUnimodularEquiv A B := by
      refine matrixUnimodularEquiv_trans (smith_normal_form_canonical A) ?_
      rw [hEq]
      exact matrixUnimodularEquiv_symm (smith_normal_form_canonical B)
    exact matrixEquiv_of_unimodularEquiv hU

/-- Mutual containment equivalence coincides with unimodular equivalence over `ℤ`
(Shoda 1930, p. 218). -/
public theorem frobenius_unimodular_equiv_iff_equiv {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℤ) :
    MatrixUnimodularEquiv A B ↔ MatrixEquiv A B := by
  constructor
  · exact matrixEquiv_of_unimodularEquiv
  · intro h
    have hEq : invariantFactor A = invariantFactor B :=
      funext (invariantFactor_eq_of_equiv h)
    refine matrixUnimodularEquiv_trans (smith_normal_form_canonical A) ?_
    rw [hEq]
    exact matrixUnimodularEquiv_symm (smith_normal_form_canonical B)

/-- Equivalence in terms of determinantal divisors (Shoda 1930, pp. 217–218). -/
public theorem frobenius_equiv_iff_detDivisor {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    MatrixEquiv A B ↔ ∀ k, detDivisor A k = detDivisor B k := by
  constructor
  · exact detDivisor_eq_of_equiv
  · intro h
    rw [frobenius_equivalence_theorem]
    intro k
    simp only [invariantFactor, h]

/-! ## Section 5: Shoda's Abelian Groups and Frobenius's Containment Theorem (pp. 218–219) -/

/-- Shoda's right-generator abelian group `𝔄` defined by `A * S_r = 0` (Shoda 1930,
pp. 218–219): generated by `n` elements `r_1, ..., r_n` subject to the `m` row relations
of `A`, i.e., `ℤ^n / range (Aᵀ)`. -/
@[nolint defsWithUnderscore] abbrev RightGroup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Type :=
  (Fin n → ℤ) ⧸ LinearMap.range (Matrix.mulVecLin Aᵀ)

/-- Shoda's left-generator abelian group `𝔄'` defined by `Z_s * A = 0` (Shoda 1930,
pp. 218–219): generated by `m` elements `s_1, ..., s_m` subject to the `n` column
relations of `A`, i.e., `ℤ^m / range A`. -/
@[nolint defsWithUnderscore] abbrev LeftGroup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Type :=
  (Fin m → ℤ) ⧸ LinearMap.range (Matrix.mulVecLin A)

/-- Unimodularly equivalent matrices define isomorphic abelian groups `RightGroup`
(Shoda 1930, p. 218). -/
public lemma rightGroup_equiv_of_unimodular {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (h : MatrixUnimodularEquiv A B) :
    Nonempty (RightGroup A ≃+ RightGroup B) := by
  rcases h with ⟨P, Q, hP, hQ, rfl⟩
  let e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin Qᵀ) (Matrix.mulVecLin (Q⁻¹)ᵀ)
      (by
        rw [← Matrix.mulVecLin_mul, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul Q hQ,
          Matrix.transpose_one, Matrix.mulVecLin_one])
      (by
        rw [← Matrix.mulVecLin_mul, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv Q hQ,
          Matrix.transpose_one, Matrix.mulVecLin_one])
  have hmap :
      Submodule.map e.toLinearMap (LinearMap.range (Matrix.mulVecLin Aᵀ)) =
        LinearMap.range (Matrix.mulVecLin (P * A * Q)ᵀ) := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
      refine ⟨(P⁻¹)ᵀ.mulVecLin y, ?_⟩
      have hPP : Pᵀ * (P⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul P hP, Matrix.transpose_one]
      simp only [e, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofLinearMap,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc,
        hPP, Matrix.mul_one]
    · rintro ⟨y, rfl⟩
      refine ⟨Aᵀ.mulVecLin (Pᵀ.mulVecLin y), ⟨Pᵀ.mulVecLin y, rfl⟩, ?_⟩
      simp only [e, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofLinearMap,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc]
  exact ⟨(Submodule.Quotient.equiv _ _ e hmap).toAddEquiv⟩

/-- For a diagonal normal form matrix `diagRect m n d` (with `d i = 0` for `i ≥ min m n`),
`RightGroup (diagRect m n d)` is isomorphic to `∀ j : Fin n, ZMod (d j)`
(Shoda 1930, p. 218). -/
public lemma rightGroup_diagRect_equiv {m n : ℕ} {d : ℕ → ℕ}
    (hzero : ∀ i, min m n ≤ i → d i = 0) :
    Nonempty (RightGroup (diagRect m n d) ≃+ (∀ j : Fin n, ZMod (d j.val))) := by
  let φ : (Fin n → ℤ) →+ (∀ j : Fin n, ZMod (d j.val)) :=
    { toFun := fun x j => (x j : ZMod (d j.val))
      map_zero' := by ext j; simp
      map_add' := fun x y => by ext j; simp }
  have hsurj : Function.Surjective φ := by
    intro y
    have h : ∀ (k : ℕ) (z : ZMod k), ∃ a : ℤ, (a : ZMod k) = z := by
      rintro (_ | k) z
      · exact ⟨z, Int.cast_id⟩
      · exact ⟨(z.val : ℤ), by simp⟩
    choose x hx using fun j => h (d j.val) (y j)
    exact ⟨x, funext hx⟩
  have hker : (LinearMap.range (Matrix.mulVecLin (diagRect m n d)ᵀ)).toAddSubgroup = φ.ker := by
    ext x
    simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, Matrix.mulVecLin_apply,
      AddMonoidHom.mem_ker]
    have hker_iff : φ x = 0 ↔ ∀ j : Fin n, (x j : ZMod (d j.val)) = 0 := by
      simp [φ, funext_iff]
    rw [hker_iff]
    simp_rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨v, rfl⟩ j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, diagRect, Matrix.of_apply]
      apply Finset.dvd_sum
      intro i _
      split_ifs with h
      · rw [h]; exact dvd_mul_right _ _
      · simp
    · intro hdvd
      choose c hc using hdvd
      refine ⟨fun i => if hi : i.val < n then c ⟨i.val, hi⟩ else 0, ?_⟩
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, diagRect, Matrix.of_apply]
      by_cases hj : j.val < m
      · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
        · simp [j.isLt, hc j]
        · intro i _ hi
          have hne : i.val ≠ j.val := fun h => hi (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 : d j.val = 0 := hzero j.val (by omega)
        rw [Finset.sum_eq_zero]
        · rw [hc j, h0]; simp
        · intro i _
          have hi := i.isLt
          have hne : i.val ≠ j.val := by omega
          simp [hne]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩

/-- For any `m × n` integer matrix `A`, `RightGroup A` is isomorphic to the direct product
`∀ j : Fin n, ZMod (invariantFactor A j)` (Shoda 1930, p. 218). -/
public lemma rightGroup_equiv_pi_zmod {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Nonempty (RightGroup A ≃+ (∀ j : Fin n, ZMod (invariantFactor A j.val))) := by
  obtain ⟨e₁⟩ := rightGroup_equiv_of_unimodular (smith_normal_form_canonical A)
  obtain ⟨e₂⟩ := rightGroup_diagRect_equiv (m := m) (n := n)
    (fun i hi => invariantFactor_eq_zero_of_ge A hi)
  exact ⟨e₁.trans e₂⟩

/-- Shoda 1930, p. 219: When `m ≤ n`, `RightGroup A` is isomorphic to the direct product
of `LeftGroup A` with a free abelian group of rank `n - m`. -/
public lemma rightGroup_equiv_leftGroup_prod {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hmn : m ≤ n) :
    Nonempty (RightGroup A ≃+ LeftGroup A × (Fin (n - m) → ℤ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_sub_cancel_left]
  obtain ⟨eA⟩ := rightGroup_equiv_pi_zmod A
  have hU : MatrixUnimodularEquiv Aᵀ (diagRect (m + r) m (invariantFactor A)) := by
    rcases smith_normal_form_canonical A with ⟨P, Q, hP, hQ, hEq⟩
    refine ⟨Qᵀ, Pᵀ, by simpa using hQ, by simpa using hP, ?_⟩
    have h' := congrArg Matrix.transpose hEq
    simp only [Matrix.transpose_mul, Matrix.mul_assoc] at h'
    rw [Matrix.mul_assoc, h']
    ext i j
    simp only [Matrix.transpose_apply, diagRect, Matrix.of_apply]
    by_cases h : i.val = j.val <;> simp [h, eq_comm]
  obtain ⟨eL₁⟩ := rightGroup_equiv_of_unimodular hU
  obtain ⟨eL₂⟩ := rightGroup_diagRect_equiv (m := m + r) (n := m) (d := invariantFactor A)
    (fun i hi => invariantFactor_eq_zero_of_ge A (by omega))
  let eL : LeftGroup A ≃+ (∀ i : Fin m, ZMod (invariantFactor A i.val)) := eL₁.trans eL₂
  have eZero : ∀ k : Fin r, ZMod (invariantFactor A (Fin.natAdd m k).val) ≃+ ℤ := fun k => by
    have h0 : invariantFactor A (Fin.natAdd m k).val = 0 :=
      invariantFactor_eq_zero_of_ge A (by simp only [Fin.val_natAdd]; omega)
    rw [h0]
    exact AddEquiv.refl ℤ
  let eSplit : (∀ j : Fin (m + r), ZMod (invariantFactor A j.val)) ≃+
      (∀ i : Fin m, ZMod (invariantFactor A i.val)) × (Fin r → ℤ) :=
    { toFun := fun f =>
        (fun i => f (Fin.castAdd r i), fun k => eZero k (f (Fin.natAdd m k)))
      invFun := fun p =>
        Fin.addCases (motive := fun j => ZMod (invariantFactor A j.val))
          (fun i => p.1 i) (fun k => (eZero k).symm (p.2 k))
      left_inv := fun f => by
        funext j
        refine Fin.addCases (motive := fun j =>
          Fin.addCases (motive := fun j => ZMod (invariantFactor A j.val))
            (fun i => f (Fin.castAdd r i))
            (fun k => (eZero k).symm (eZero k (f (Fin.natAdd m k)))) j = f j) ?_ ?_ j
        · intro i
          simp [Fin.addCases_left]
        · intro k
          simp [Fin.addCases_right]
      right_inv := fun p => by
        rcases p with ⟨g, h⟩
        ext i
        · simp [Fin.addCases_left]
        · simp [Fin.addCases_right]
      map_add' := fun f₁ f₂ => by
        ext i
        · rfl
        · exact map_add (eZero i) _ _ }
  exact ⟨(eA.trans eSplit).trans (eL.symm.prodCongr (AddEquiv.refl (Fin r → ℤ)))⟩

/-- For any `m × n` integer matrix `A`, `LeftGroup A` is isomorphic to the direct product
`∀ i : Fin m, ZMod (invariantFactor A i)` (Shoda 1930, p. 218: `𝔄_e = 𝔄'_e`). -/
public lemma leftGroup_equiv_pi_zmod {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Nonempty (LeftGroup A ≃+ (∀ i : Fin m, ZMod (invariantFactor A i.val))) := by
  obtain ⟨e⟩ := rightGroup_equiv_pi_zmod Aᵀ
  have hInv : invariantFactor Aᵀ = invariantFactor A :=
    funext (invariantFactor_transpose A)
  rw [hInv] at e
  exact ⟨e⟩

/-- Shoda 1930, p. 219 (dual dimension case): When `n ≤ m`, `LeftGroup A` is isomorphic to
the direct product of `RightGroup A` with a free abelian group of rank `m - n`. -/
public lemma leftGroup_equiv_rightGroup_prod {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hnm : n ≤ m) :
    Nonempty (LeftGroup A ≃+ RightGroup A × (Fin (m - n) → ℤ)) :=
  rightGroup_equiv_leftGroup_prod Aᵀ hnm

/-- Shoda 1930, p. 219: Setting `B̄ = P * A`, `RightGroup (P * A)` surjects onto
`RightGroup A` ("`𝔄` ist der durch `B̄ S_r = 0` definierten Gruppe `𝔅̄` homomorph"). -/
public lemma surjective_rightGroup_mul_left {m n : ℕ}
    (P : Matrix (Fin m) (Fin m) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ f : RightGroup (P * A) →+ RightGroup A, Function.Surjective f := by
  have hle : LinearMap.range (Matrix.mulVecLin (P * A)ᵀ) ≤
      LinearMap.range (Matrix.mulVecLin Aᵀ) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Pᵀ.mulVec v, by simp only [Matrix.mulVecLin_apply, Matrix.transpose_mul,
      Matrix.mulVec_mulVec]⟩
  exact ⟨(Submodule.factor hle).toAddMonoidHom, Submodule.factor_surjective hle⟩

/-- Shoda 1930, p. 219: Setting `B = B̄ * Q`, `LeftGroup (B̄ * Q)` surjects onto
`LeftGroup B̄`. -/
public lemma surjective_leftGroup_mul_right {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ) :
    ∃ f : LeftGroup (B * Q) →+ LeftGroup B, Function.Surjective f := by
  have hle : LinearMap.range (Matrix.mulVecLin (B * Q)) ≤
      LinearMap.range (Matrix.mulVecLin B) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Q.mulVec v, by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
  exact ⟨(Submodule.factor hle).toAddMonoidHom, Submodule.factor_surjective hle⟩

/-- Shoda 1930, p. 219: When `m ≤ n` and `A` is contained in `B`, `RightGroup B` surjects
onto `RightGroup A` ("`𝔄` ist zu `𝔅` homomorph"). -/
public lemma surjective_rightGroup_of_contained {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hmn : m ≤ n) (h : MatrixContained A B) :
    ∃ f : RightGroup B →+ RightGroup A, Function.Surjective f := by
  rcases h with ⟨P, Q, rfl⟩
  obtain ⟨f₁, hf₁⟩ := surjective_rightGroup_mul_left P A
  obtain ⟨f₂, hf₂⟩ := surjective_leftGroup_mul_right (P * A) Q
  obtain ⟨eB⟩ := rightGroup_equiv_leftGroup_prod (P * A * Q) hmn
  obtain ⟨ePA⟩ := rightGroup_equiv_leftGroup_prod (P * A) hmn
  let mid : LeftGroup (P * A * Q) × (Fin (n - m) → ℤ) →+
      LeftGroup (P * A) × (Fin (n - m) → ℤ) :=
    AddMonoidHom.prodMap f₂ (AddMonoidHom.id _)
  refine ⟨f₁.comp (ePA.symm.toAddMonoidHom.comp (mid.comp eB.toAddMonoidHom)), ?_⟩
  change Function.Surjective (⇑f₁ ∘ ⇑ePA.symm ∘ Prod.map ⇑f₂ id ∘ ⇑eB)
  exact hf₁.comp (ePA.symm.surjective.comp
    ((hf₂.prodMap Function.surjective_id).comp eB.surjective))

/-- No surjective additive homomorphism exists from `ℤ^s` onto `(ZMod p)^t` when `p` is
prime and `s < t`. -/
public lemma not_surjective_int_to_zmod_prime {s t p : ℕ} (hp : Nat.Prime p) (hst : s < t)
    (g : (Fin s → ℤ) →+ (Fin t → ZMod p)) : ¬ Function.Surjective g := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro hsurj
  let h : (Fin s → ZMod p) → (Fin t → ZMod p) := fun x => g (fun i => ((x i).val : ℤ))
  have hh : Function.Surjective h := by
    intro b
    obtain ⟨y, rfl⟩ := hsurj b
    refine ⟨fun i => (y i : ZMod p), ?_⟩
    have hdvd : ∀ i : Fin s, (p : ℤ) ∣ y i - ((y i : ZMod p).val : ℤ) := by
      intro i
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp
    choose q hq using hdvd
    have hy : y = (fun i => ((y i : ZMod p).val : ℤ)) + p • q := by
      ext i
      have hi := hq i
      change y i = ((y i : ZMod p).val : ℤ) + p • q i
      rw [nsmul_eq_mul]
      linarith
    conv_rhs => rw [hy]
    rw [map_add, map_nsmul]
    have hp0 : p • g q = 0 := by
      ext j
      simp [nsmul_eq_mul]
    rw [hp0, add_zero]
  have hle := Fintype.card_le_of_surjective h hh
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
  have hlt : p ^ s < p ^ t := Nat.pow_lt_pow_right hp.one_lt hst
  omega

/-- For `d > 0`, prime `p`, and `a : ℕ`, if `a = 0` or `p ∣ a / gcd(a, d)`, then
the subgroup `d • (ZMod a)` admits a surjective homomorphism onto `ZMod p`. -/
public lemma exists_surjective_nsmul_range_to_zmod_prime {a d p : ℕ} (hd : 0 < d)
    (hp : Nat.Prime p) (hdiv : a = 0 ∨ p ∣ a / Nat.gcd a d) :
    ∃ φ : (nsmulAddMonoidHom d : ZMod a →+ ZMod a).range →+ ZMod p,
      Function.Surjective φ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpa : p ∣ a := by
    rcases hdiv with rfl | h
    · exact dvd_zero p
    · exact dvd_trans h (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a d))
  let f : ZMod a →+ ZMod a := nsmulAddMonoidHom d
  let ψ : ZMod a →+ ZMod p := (ZMod.castHom hpa (ZMod p)).toAddMonoidHom
  have hψ : Function.Surjective ψ := fun y =>
    ⟨(y.val : ZMod a), by
      change (ZMod.castHom hpa (ZMod p)) (y.val : ZMod a) = y
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hker : ∀ x ∈ f.ker, ψ x = 0 := by
    intro x hx
    change d • x = 0 at hx
    by_cases ha : a = 0
    · subst ha
      rw [nsmul_eq_mul] at hx
      have hx0 : x = 0 := (mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr hd.ne')
      rw [hx0, map_zero]
    · have : NeZero a := ⟨ha⟩
      have hpd : p ∣ a / a.gcd d := hdiv.resolve_left ha
      have had : a ∣ d * x.val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
        exact hx
      have hg : 0 < a.gcd d := Nat.gcd_pos_of_pos_right a hd
      have hcop : Nat.Coprime (a / a.gcd d) (d / a.gcd d) := Nat.coprime_div_gcd_div_gcd hg
      have hdvd1 : a.gcd d * (a / a.gcd d) ∣ a.gcd d * ((d / a.gcd d) * x.val) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a d), ← mul_assoc,
          Nat.mul_div_cancel' (Nat.gcd_dvd_right a d)]
        exact had
      have hdvd2 : a / a.gcd d ∣ (d / a.gcd d) * x.val := (Nat.mul_dvd_mul_iff_left hg).mp hdvd1
      have hpx : p ∣ x.val := dvd_trans hpd (hcop.dvd_of_dvd_mul_left hdvd2)
      rw [← ZMod.natCast_zmod_val x]
      change (ZMod.castHom hpa (ZMod p)) (x.val : ZMod a) = 0
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
      exact hpx
  let e : (ZMod a ⧸ f.ker) ≃+ f.range := QuotientAddGroup.quotientKerEquivRange f
  let q : (ZMod a ⧸ f.ker) →+ ZMod p := QuotientAddGroup.lift f.ker ψ hker
  refine ⟨q.comp e.symm.toAddMonoidHom, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := hψ y
  exact ⟨e (QuotientAddGroup.mk x), by
    change q (e.symm (e (QuotientAddGroup.mk x))) = ψ x
    rw [e.symm_apply_apply]
    rfl⟩

/-- Core group-theoretic divisibility lemma (Shoda 1930, p. 219):
if `a, b : Fin n → ℕ` are divisibility chains (`a 0 ∣ a 1 ∣ ⋯` and `b 0 ∣ b 1 ∣ ⋯`)
and there is a surjective homomorphism `(∀ i, ZMod (b i)) →+ (∀ i, ZMod (a i))`,
then `a i ∣ b i` for every `i : Fin n`. -/
public lemma dvd_of_surjective_pi_zmod {n : ℕ} {a b : Fin n → ℕ}
    (ha : ∀ i j : Fin n, i ≤ j → a i ∣ a j)
    (hb : ∀ i j : Fin n, i ≤ j → b i ∣ b j)
    (f : (∀ i : Fin n, ZMod (b i)) →+ (∀ i : Fin n, ZMod (a i)))
    (hf : Function.Surjective f) :
    ∀ i : Fin n, a i ∣ b i := by
  intro k
  by_cases hbk : b k = 0
  · rw [hbk]; exact dvd_zero _
  have hd : 0 < b k := Nat.pos_of_ne_zero hbk
  by_contra hndvd
  set d := b k
  have hp_ex : ∃ p : ℕ, Nat.Prime p ∧ (a k = 0 ∨ p ∣ a k / Nat.gcd (a k) d) := by
    by_cases hak : a k = 0
    · exact ⟨2, Nat.prime_two, Or.inl hak⟩
    · have hne1 : a k / Nat.gcd (a k) d ≠ 1 := by
        intro h1
        have hEq : a k = Nat.gcd (a k) d := by
          have := Nat.mul_div_cancel' (Nat.gcd_dvd_left (a k) d)
          rw [h1, mul_one] at this
          exact this.symm
        exact hndvd (hEq ▸ Nat.gcd_dvd_right (a k) d)
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
      exact ⟨p, hp, Or.inr hpdvd⟩
  rcases hp_ex with ⟨p, hp, hpk⟩
  have hp_ge : ∀ j : Fin n, k ≤ j → a j = 0 ∨ p ∣ a j / Nat.gcd (a j) d := by
    intro j hkj
    by_cases haj : a j = 0
    · exact Or.inl haj
    · right
      have hak : a k ≠ 0 := by
        intro h0
        have := ha k j hkj
        rw [h0, zero_dvd_iff] at this
        exact haj this
      have hpk' : p ∣ a k / Nat.gcd (a k) d := hpk.resolve_left hak
      rcases ha k j hkj with ⟨c, hc⟩
      have hgdvd : Nat.gcd (a j) d ∣ c * Nat.gcd (a k) d := by
        rw [← Nat.gcd_mul_left]
        refine Nat.dvd_gcd ?_ (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) c)
        rw [mul_comm, ← hc]
        exact Nat.gcd_dvd_left _ _
      rcases hgdvd with ⟨m, hm⟩
      have hmul : Nat.gcd (a j) d * (a j / Nat.gcd (a j) d) =
          Nat.gcd (a j) d * (m * (a k / Nat.gcd (a k) d)) := by
        calc
          Nat.gcd (a j) d * (a j / Nat.gcd (a j) d) = a j :=
            Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
          _ = a k * c := hc
          _ = (Nat.gcd (a k) d * (a k / Nat.gcd (a k) d)) * c := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left (a k) d)]
          _ = (c * Nat.gcd (a k) d) * (a k / Nat.gcd (a k) d) := by ring
          _ = (Nat.gcd (a j) d * m) * (a k / Nat.gcd (a k) d) := by rw [hm]
          _ = Nat.gcd (a j) d * (m * (a k / Nat.gcd (a k) d)) := by ring
      have hgj_pos : 0 < Nat.gcd (a j) d := Nat.gcd_pos_of_pos_right _ hd
      have hdiv : a j / Nat.gcd (a j) d = m * (a k / Nat.gcd (a k) d) :=
        Nat.eq_of_mul_eq_mul_left hgj_pos hmul
      exact dvd_trans hpk' ⟨m, by rw [hdiv, mul_comm]⟩
  let s : ℕ := n - 1 - k.val
  let t : ℕ := n - k.val
  have hst : s < t := by omega
  let idx : Fin t → Fin n := fun r => ⟨k.val + r.val, by omega⟩
  have hidx_ge : ∀ r : Fin t, k ≤ idx r := fun r => by
    change k.val ≤ k.val + r.val
    omega
  let idx2 : Fin s → Fin n := fun j => ⟨k.val + 1 + j.val, by omega⟩
  have hidx2_inj : Function.Injective idx2 := by
    intro j₁ j₂ h
    ext
    have hval := congrArg Fin.val h
    dsimp [idx2] at hval
    omega
  have hφ_ex : ∀ (i : Fin n), k ≤ i →
      ∃ φ : (nsmulAddMonoidHom d : ZMod (a i) →+ ZMod (a i)).range →+ ZMod p,
        Function.Surjective φ := fun i hi =>
    exists_surjective_nsmul_range_to_zmod_prime hd hp (hp_ge i hi)
  let φ : ∀ (i : Fin n), k ≤ i →
      (nsmulAddMonoidHom d : ZMod (a i) →+ ZMod (a i)).range →+ ZMod p :=
    fun i hi => Classical.choose (hφ_ex i hi)
  have hφ_surj : ∀ (i : Fin n) (hi : k ≤ i), Function.Surjective (φ i hi) :=
    fun i hi => Classical.choose_spec (hφ_ex i hi)
  let u₀ : (Fin s → ℤ) →+ (∀ i : Fin n, ZMod (b i)) :=
    { toFun := fun x => ∑ j : Fin s, Pi.single (M
        := fun i => ZMod (b i)) (idx2 j) (x j : ZMod (b (idx2 j)))
      map_zero' := by simp
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Pi.single_add] }
  let g : (Fin s → ℤ) →+ (Fin t → ZMod p) :=
    AddMonoidHom.pi fun r : Fin t =>
      (φ (idx r) (hidx_ge r)).comp
        ((nsmulAddMonoidHom d).rangeRestrict.comp
          ((Pi.evalAddMonoidHom (fun i => ZMod (a i)) (idx r)).comp (f.comp u₀)))
  refine not_surjective_int_to_zmod_prime hp hst g ?_
  intro v
  have hw_ex : ∀ (i : Fin n) (hi : k ≤ i), ∃ z : ZMod (a i),
      φ i hi ((nsmulAddMonoidHom d).rangeRestrict z) = v ⟨i.val - k.val, by omega⟩ := by
    intro i hi
    obtain ⟨⟨y, hy⟩, hy_eq⟩ := hφ_surj i hi (v ⟨i.val - k.val, by omega⟩)
    obtain ⟨z, hz⟩ := hy
    refine ⟨z, ?_⟩
    have hsub : (nsmulAddMonoidHom d).rangeRestrict z = ⟨y, ⟨z, hz⟩⟩ := Subtype.ext hz
    rw [hsub, hy_eq]
  let w : ∀ i : Fin n, ZMod (a i) := fun i =>
    if hi : k ≤ i then Classical.choose (hw_ex i hi) else 0
  obtain ⟨y, hy⟩ := hf w
  have hint_surj : ∀ (m : ℕ) (u : ZMod m), ∃ z : ℤ, (z : ZMod m) = u := by
    intro m u
    cases m with
    | zero => exact ⟨u, rfl⟩
    | succ m => exact ⟨(u.val : ℤ), by simp⟩
  let x : Fin s → ℤ := fun j => Classical.choose (hint_surj (b (idx2 j)) (y (idx2 j)))
  have hx_spec : ∀ j : Fin s, (x j : ZMod (b (idx2 j))) = y (idx2 j) :=
    fun j => Classical.choose_spec (hint_surj (b (idx2 j)) (y (idx2 j)))
  have hnsmul_self : ∀ (m : ℕ) (u : ZMod m), m • u = 0 := by
    intro m u
    cases m with
    | zero => simp
    | succ m => rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hdu : d • u₀ x = d • y := by
    funext i
    simp only [Pi.smul_apply]
    by_cases hik : i ≤ k
    · have hu0 : u₀ x i = 0 := by
        dsimp only [u₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : i ≠ idx2 j := by
          intro heq
          have h1 : i.val ≤ k.val := hik
          have h2 : i.val = k.val + 1 + j.val := congrArg Fin.val heq
          omega
        exact Pi.single_eq_of_ne hne _
      rw [hu0, smul_zero]
      rcases hb i k hik with ⟨c, hc⟩
      have hd_eq : d = b i * c := hc
      rw [hd_eq, mul_comm, mul_smul, hnsmul_self, smul_zero]
    · obtain ⟨j, rfl⟩ : ∃ j : Fin s, idx2 j = i := by
        refine ⟨⟨i.val - (k.val + 1), by omega⟩, Fin.ext ?_⟩
        dsimp [idx2]
        have : k.val < i.val := not_le.mp hik
        omega
      have hui : u₀ x (idx2 j) = y (idx2 j) := by
        dsimp only [u₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · rw [Pi.single_eq_same, hx_spec j]
        · intro j' _ hj'
          exact Pi.single_eq_of_ne (fun h => hj' (hidx2_inj h.symm)) _
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [hui]
  refine ⟨x, ?_⟩
  funext r
  have hf_eq : d • f (u₀ x) = d • w := by
    calc d • f (u₀ x) = f (d • u₀ x) := (map_nsmul f d (u₀ x)).symm
      _ = f (d • y) := by rw [hdu]
      _ = d • f y := map_nsmul f d y
      _ = d • w := by rw [hy]
  have hcoord : d • f (u₀ x) (idx r) = d • w (idx r) := congrFun hf_eq (idx r)
  have hrr : (nsmulAddMonoidHom d).rangeRestrict (f (u₀ x) (idx r)) =
      (nsmulAddMonoidHom d).rangeRestrict (w (idx r)) := Subtype.ext hcoord
  change φ (idx r) (hidx_ge r) ((nsmulAddMonoidHom d).rangeRestrict (f (u₀ x) (idx r))) = v r
  rw [hrr]
  have hw_idx : w (idx r) = Classical.choose (hw_ex (idx r) (hidx_ge r)) := dite_eq_left (hidx_ge r)
  rw [hw_idx, Classical.choose_spec (hw_ex (idx r) (hidx_ge r))]
  congr 1
  ext
  dsimp [idx]
  omega

end Papers.shoda_gruppentheoretischer_matrizen_1930
