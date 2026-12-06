/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.shoda_gruppentheoretischer_matrizen_1930.Part1
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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

/-- Frobenius's Containment Theorem in unified invariant-factor form (Shoda 1930, pp. 218–219):
`A` is contained in `B` iff `invariantFactor A k ∣ invariantFactor B k` for all `k`. -/
public lemma frobenius_containment_iff_dvd {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    MatrixContained A B ↔ ∀ k, invariantFactor A k ∣ invariantFactor B k := by
  have hnec : ∀ {p q : ℕ} (M N : Matrix (Fin p) (Fin q) ℤ), p ≤ q →
      MatrixContained M N → ∀ k, invariantFactor M k ∣ invariantFactor N k := by
    intro p q M N hpq hMN k
    obtain ⟨f, hf⟩ := surjective_rightGroup_of_contained hpq hMN
    obtain ⟨eM⟩ := rightGroup_equiv_pi_zmod M
    obtain ⟨eN⟩ := rightGroup_equiv_pi_zmod N
    let g : (∀ j : Fin q, ZMod (invariantFactor N j.val)) →+
        (∀ j : Fin q, ZMod (invariantFactor M j.val)) :=
      eM.toAddMonoidHom.comp (f.comp eN.symm.toAddMonoidHom)
    have hg : Function.Surjective g :=
      eM.surjective.comp (hf.comp eN.symm.surjective)
    have hdvd_fin := dvd_of_surjective_pi_zmod
      (fun i j hij => invariantFactor_dvd M hij)
      (fun i j hij => invariantFactor_dvd N hij) g hg
    by_cases hk : k < q
    · exact hdvd_fin ⟨k, hk⟩
    · have hge : min p q ≤ k := le_trans (min_le_right p q) (Nat.le_of_not_lt hk)
      rw [invariantFactor_eq_zero_of_ge M hge, invariantFactor_eq_zero_of_ge N hge]
  constructor
  · intro hAB
    by_cases hmn : m ≤ n
    · exact hnec A B hmn hAB
    · intro k
      rw [← invariantFactor_transpose A k, ← invariantFactor_transpose B k]
      exact hnec Aᵀ Bᵀ (Nat.le_of_not_le hmn) (matrixContained_transpose_iff.mpr hAB) k
  · intro hdvd
    refine matrixContained_trans
      (matrixEquiv_of_unimodularEquiv (smith_normal_form_canonical A)).1 ?_
    refine matrixContained_trans ?_
      (matrixEquiv_of_unimodularEquiv (smith_normal_form_canonical B)).2
    let q : ℕ → ℕ := fun k =>
      if invariantFactor A k = 0 then 0 else invariantFactor B k / invariantFactor A k
    have hq : ∀ k, q k * invariantFactor A k = invariantFactor B k := fun k => by
      dsimp only [q]
      split_ifs with h0
      · have hB0 : invariantFactor B k = 0 := zero_dvd_iff.mp (h0 ▸ hdvd k)
        simp [h0, hB0]
      · exact Nat.div_mul_cancel (hdvd k)
    refine ⟨diagRect m m q, 1, ?_⟩
    rw [Matrix.mul_one]
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [diagRect_apply_same _ rfl]
      by_cases hij : i.val = j.val
      · rw [diagRect_apply_same _ hij, diagRect_apply_same _ hij]
        exact_mod_cast hq i.val
      · rw [diagRect_apply_ne _ hij, diagRect_apply_ne _ hij, mul_zero]
    · intro l _ hli
      have hne : i.val ≠ l.val := fun h => hli (Fin.ext h.symm)
      rw [diagRect_apply_ne _ hne, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- Frobenius's Containment Theorem (Shoda 1930, pp. 218–219, "Frobeniussche
Enthaltenseinsatz"): `A` is contained in `B` if and only if `rank B ≤ rank A` and
every `k`-th elementary divisor of `B` (for `k < rank B`) is divisible by the `k`-th
elementary divisor of `A`. -/
public theorem frobenius_containment_theorem {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    MatrixContained A B ↔
      intMatrixRank B ≤ intMatrixRank A ∧
      ∀ k < intMatrixRank B, invariantFactor A k ∣ invariantFactor B k := by
  rw [frobenius_containment_iff_dvd]
  constructor
  · intro h
    refine ⟨?_, fun k _ => h k⟩
    by_contra hlt
    push Not at hlt
    have hA : invariantFactor A (intMatrixRank A) = 0 := by
      by_contra hne
      exact (lt_irrefl _) ((invariantFactor_ne_zero_iff_lt_rank A _).mp hne)
    have hB : invariantFactor B (intMatrixRank A) ≠ 0 :=
      (invariantFactor_ne_zero_iff_lt_rank B _).mpr hlt
    have h0 := h (intMatrixRank A)
    rw [hA, zero_dvd_iff] at h0
    exact hB h0
  · rintro ⟨_, hdvd⟩ k
    by_cases hk : k < intMatrixRank B
    · exact hdvd k hk
    · have hB : invariantFactor B k = 0 := by
        by_contra hne
        exact hk ((invariantFactor_ne_zero_iff_lt_rank B k).mp hne)
      rw [hB]
      exact dvd_zero _

/-! ## Section 6: Relative Containment and Relative Equivalence Modulo `d` (p. 219) -/

/-- Relative containment modulo `d` (Shoda 1930, p. 219): there exist square integer
matrices `P, Q` such that `P * A * Q ≡ B (mod d)` entrywise. -/
@[expose, nolint defsWithUnderscore] def MatrixContainedMod {m n : ℕ} (d : ℕ)
    (A B : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ (P : Matrix (Fin m) (Fin m) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ),
    ∀ i j, (d : ℤ) ∣ (P * A * Q - B) i j

/-- Relative equivalence modulo `d` (Shoda 1930, p. 219): mutual relative containment
modulo `d`. -/
@[expose, nolint defsWithUnderscore] def MatrixEquivMod {m n : ℕ} (d : ℕ)
    (A B : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  MatrixContainedMod d A B ∧ MatrixContainedMod d B A

/-- Shoda's finite right-generator abelian group modulo `d` (Shoda 1930, p. 219):
`(ZMod d)^n / range (Aᵀ mod d)`. -/
@[nolint defsWithUnderscore] abbrev RightGroupMod {m n : ℕ} (d : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) : Type :=
  (Fin n → ZMod d) ⧸
    LinearMap.range (Matrix.mulVecLin (Aᵀ.map (Int.castRingHom (ZMod d))))

/-- Shoda's finite left-generator abelian group modulo `d` (Shoda 1930, p. 219):
`(ZMod d)^m / range (A mod d)`. -/
@[nolint defsWithUnderscore] abbrev LeftGroupMod {m n : ℕ} (d : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) : Type :=
  (Fin m → ZMod d) ⧸
    LinearMap.range (Matrix.mulVecLin (A.map (Int.castRingHom (ZMod d))))

/-- `RightGroupMod d A` is isomorphic to `∀ j : Fin n, ZMod (Nat.gcd (invariantFactor A j) d)`
(Shoda 1930, p. 219). -/
public lemma rightGroupMod_equiv_pi_zmod {m n : ℕ} (d : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    Nonempty (RightGroupMod d A ≃+
      (∀ j : Fin n, ZMod (Nat.gcd (invariantFactor A j.val) d))) := by
  obtain ⟨P, Q, hP, hQ, hPAQ⟩ := smith_normal_form_canonical A
  let φ : ℤ →+* ZMod d := Int.castRingHom (ZMod d)
  let B : Matrix (Fin m) (Fin n) ℤ := diagRect m n (invariantFactor A)
  let P' := P.map φ
  let Pinv' := P⁻¹.map φ
  let Q' := Q.map φ
  let Qinv' := Q⁻¹.map φ
  let A' := A.map φ
  let B' := B.map φ
  have hmap_mul : ∀ {a b c : ℕ} (M₁ : Matrix (Fin a) (Fin b) ℤ) (M₂ : Matrix (Fin b) (Fin c) ℤ),
      (M₁ * M₂).map φ = M₁.map φ * M₂.map φ := fun M₁ M₂ => by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  have hmap_one : ∀ {a : ℕ}, (1 : Matrix (Fin a) (Fin a) ℤ).map φ = 1 := by
    intro a
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hPinvP' : Pinv' * P' = 1 := by
    rw [← hmap_mul, Matrix.nonsing_inv_mul P hP, hmap_one]
  have hQQinv' : Q' * Qinv' = 1 := by
    rw [← hmap_mul, Matrix.mul_nonsing_inv Q hQ, hmap_one]
  have hQinvQ' : Qinv' * Q' = 1 := by
    rw [← hmap_mul, Matrix.nonsing_inv_mul Q hQ, hmap_one]
  have hPAQ' : P' * A' * Q' = B' := by
    rw [← hmap_mul, ← hmap_mul, hPAQ]
  let eQ : (Fin n → ZMod d) ≃ₗ[ZMod d] (Fin n → ZMod d) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin Q'ᵀ) (Matrix.mulVecLin Qinv'ᵀ)
      (by
        ext v i
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          LinearMap.id_apply, ← Matrix.transpose_mul, hQinvQ', Matrix.transpose_one,
          Matrix.one_mulVec])
      (by
        ext v i
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          LinearMap.id_apply, ← Matrix.transpose_mul, hQQinv', Matrix.transpose_one,
          Matrix.one_mulVec])
  have hmap : Submodule.map eQ.toLinearMap
      (LinearMap.range (Matrix.mulVecLin (Aᵀ.map φ))) =
      LinearMap.range (Matrix.mulVecLin (Bᵀ.map φ)) := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨Pinv'ᵀ.mulVec v, ?_⟩
      change B'ᵀ.mulVec (Pinv'ᵀ.mulVec v) = Q'ᵀ.mulVec (A'ᵀ.mulVec v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        ← Matrix.transpose_mul, ← hPAQ', ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hPinvP', Matrix.one_mul]
    · rintro ⟨v, rfl⟩
      refine ⟨A'ᵀ.mulVec (P'ᵀ.mulVec v), ⟨P'ᵀ.mulVec v, rfl⟩, ?_⟩
      change Q'ᵀ.mulVec (A'ᵀ.mulVec (P'ᵀ.mulVec v)) = B'ᵀ.mulVec v
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        ← Matrix.transpose_mul, ← Matrix.mul_assoc, hPAQ']
  let e₁ : RightGroupMod d A ≃+ RightGroupMod d B :=
    (Submodule.Quotient.equiv _ _ eQ hmap).toAddEquiv
  let f : (Fin n → ZMod d) →+ (∀ j : Fin n, ZMod (Nat.gcd (invariantFactor A j.val) d)) :=
    { toFun := fun v j =>
        ZMod.castHom (Nat.gcd_dvd_right (invariantFactor A j.val) d) _ (v j)
      map_zero' := by ext j; simp
      map_add' := fun u v => by ext j; simp [map_add] }
  have hf_surj : Function.Surjective f := by
    intro y
    choose z hz using fun j => ZMod.intCast_surjective (y j)
    refine ⟨fun j => (z j : ZMod d), ?_⟩
    ext j
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_intCast, hz]
  have hker : (LinearMap.range (Matrix.mulVecLin (Bᵀ.map φ))).toAddSubgroup = f.ker := by
    ext v
    simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨w, rfl⟩
      ext j
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Matrix.transpose_apply]
      have hsum : ∑ i : Fin m, (φ (B i j)) * w i =
          if h : j.val < m then ((invariantFactor A j.val : ℤ) : ZMod d) * w ⟨j.val, h⟩ else 0 := by
        split_ifs with h
        · rw [Finset.sum_eq_single ⟨j.val, h⟩]
          · dsimp only [B]
            rw [diagRect_apply_same (invariantFactor A) (i := ⟨j.val, h⟩) (j := j) rfl]
            simp only [φ, eq_intCast, Int.cast_natCast]
          · intro i _ hi
            have hne : i.val ≠ j.val := fun heq => hi (Fin.ext heq)
            simp only [B, diagRect_apply_ne _ hne, map_zero, zero_mul]
          · intro habs
            exact absurd (Finset.mem_univ _) habs
        · apply Finset.sum_eq_zero
          intro i _
          have hne : i.val ≠ j.val := fun heq => h (heq ▸ i.isLt)
          simp only [B, diagRect_apply_ne _ hne, map_zero, zero_mul]
      rw [hsum]
      split_ifs with h
      · rw [map_mul, map_intCast]
        have hzero : ((invariantFactor A j.val : ℤ) :
            ZMod (Nat.gcd (invariantFactor A j.val) d)) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
        rw [hzero, zero_mul]
      · simp
    · intro hv
      have hcoord : ∀ j : Fin n, ∃ c : ZMod d,
          ((invariantFactor A j.val : ℤ) : ZMod d) * c = v j := by
        intro j
        obtain ⟨z, hz⟩ := ZMod.intCast_surjective (v j)
        have hfj : (z : ZMod (Nat.gcd (invariantFactor A j.val) d)) = 0 := by
          have := congrFun hv j
          simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, ← hz,
            map_intCast] at this
          exact this
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hfj
        rcases hfj with ⟨q, hq⟩
        refine ⟨((Nat.gcdA (invariantFactor A j.val) d * q : ℤ) : ZMod d), ?_⟩
        rw [← hz]
        have hbez : (Nat.gcd (invariantFactor A j.val) d : ℤ) =
            (invariantFactor A j.val : ℤ) * Nat.gcdA (invariantFactor A j.val) d +
            (d : ℤ) * Nat.gcdB (invariantFactor A j.val) d :=
          Nat.gcd_eq_gcd_ab (invariantFactor A j.val) d
        have hEq : (z : ZMod d) =
            ((invariantFactor A j.val : ℤ) : ZMod d) *
              ((Nat.gcdA (invariantFactor A j.val) d * q : ℤ) : ZMod d) +
            ((d : ℤ) : ZMod d) *
              ((Nat.gcdB (invariantFactor A j.val) d * q : ℤ) : ZMod d) := by
          rw [hq, hbez]
          push_cast
          ring
        rw [hEq]
        simp
      choose c hc using hcoord
      refine ⟨fun i => if h : i.val < n then c ⟨i.val, h⟩ else 0, ?_⟩
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Matrix.transpose_apply]
      by_cases hjm : j.val < m
      · rw [Finset.sum_eq_single ⟨j.val, hjm⟩]
        · dsimp only [B]
          rw [diagRect_apply_same (invariantFactor A) (i := ⟨j.val, hjm⟩) (j := j) rfl]
          simpa only [φ, eq_intCast, Int.cast_natCast, j.isLt, ↓reduceDIte] using hc j
        · intro i _ hi
          have hne : i.val ≠ j.val := fun heq => hi (Fin.ext heq)
          simp only [B, diagRect_apply_ne _ hne, map_zero, zero_mul]
        · intro habs
          exact absurd (Finset.mem_univ _) habs
      · have hzero_inv : invariantFactor A j.val = 0 :=
          invariantFactor_eq_zero_of_ge A (le_trans (min_le_left m n) (Nat.le_of_not_lt hjm))
        have hvj : v j = 0 := by
          have := hc j
          simp [hzero_inv] at this
          exact this.symm
        rw [hvj]
        apply Finset.sum_eq_zero
        intro i _
        have hne : i.val ≠ j.val := fun heq => hjm (heq ▸ i.isLt)
        simp only [B, diagRect_apply_ne _ hne, map_zero, zero_mul]
  let e₂ : RightGroupMod d B ≃+ (∀ j : Fin n, ZMod (Nat.gcd (invariantFactor A j.val) d)) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj)
  exact ⟨e₁.trans e₂⟩

/-- When `m ≤ n`, `RightGroupMod d A` is isomorphic to `LeftGroupMod d A × (Fin (n - m) → ZMod d)`
(Shoda 1930, p. 219). -/
public lemma rightGroupMod_equiv_leftGroupMod_prod {m n : ℕ} (d : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) (hmn : m ≤ n) :
    Nonempty (RightGroupMod d A ≃+ LeftGroupMod d A × (Fin (n - m) → ZMod d)) := by
  have hinv : invariantFactor Aᵀ = invariantFactor A :=
    funext (invariantFactor_transpose A)
  obtain ⟨eR⟩ := rightGroupMod_equiv_pi_zmod d A
  obtain ⟨eL⟩ := rightGroupMod_equiv_pi_zmod d Aᵀ
  rw [hinv] at eL
  let f : ℕ → ℕ := fun k => Nat.gcd (invariantFactor A k) d
  have hcast : ∀ {a b : ℕ}, a = b → ZMod a ≃+ ZMod b := by
    rintro a _ rfl
    exact AddEquiv.refl _
  have hf_ge : ∀ (j : Fin n), ¬ j.val < m → f j.val = d := fun j hj => by
    have hmin : min m n ≤ j.val := by omega
    simp only [f, invariantFactor_eq_zero_of_ge A hmin, Nat.gcd_zero_left]
  let eSplit : (∀ j : Fin n, ZMod (f j.val)) ≃+
      (∀ i : Fin m, ZMod (f i.val)) × (Fin (n - m) → ZMod d) :=
    { toFun := fun v =>
        (fun i => v ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩,
         fun k => hcast (hf_ge ⟨m + k.val, by omega⟩ (by dsimp; omega)) (v ⟨m + k.val, by omega⟩))
      invFun := fun p j =>
        if h : j.val < m then
          p.1 ⟨j.val, h⟩
        else
          (hcast (hf_ge j h)).symm (p.2 ⟨j.val - m, by omega⟩)
      left_inv := fun v => by
        funext j
        dsimp only
        split_ifs with h
        · rfl
        · have haux : ∀ (j' : Fin n) (h' : ¬ j'.val < m), j' = j →
              (hcast (hf_ge j h)).symm (hcast (hf_ge j' h') (v j')) = v j := by
            rintro _ _ rfl
            exact AddEquiv.symm_apply_apply _ _
          exact haux ⟨m + (j.val - m), by omega⟩ (by dsimp; omega) (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨p₁, p₂⟩ => by
        apply Prod.ext
        · funext i
          dsimp only
          rw [dite_eq_left i.isLt]
        · funext k
          dsimp only
          rw [dite_eq_right (by omega), AddEquiv.apply_symm_apply]
          exact congrArg p₂ (Fin.ext (by dsimp; omega))
      map_add' := fun v w => by
        apply Prod.ext
        · funext i; rfl
        · funext k; exact map_add _ _ _ }
  exact ⟨eR.trans (eSplit.trans (eL.symm.prodCongr (AddEquiv.refl _)))⟩

/-- Shoda 1930, p. 219: When `m ≤ n` and `A` is relatively contained in `B` modulo `d`,
`RightGroupMod d B` surjects onto `RightGroupMod d A`. -/
public lemma surjective_rightGroupMod_of_containedMod {m n : ℕ} (d : ℕ)
    {A B : Matrix (Fin m) (Fin n) ℤ} (hmn : m ≤ n) (h : MatrixContainedMod d A B) :
    ∃ f : RightGroupMod d B →+ RightGroupMod d A, Function.Surjective f := by
  rcases h with ⟨P, Q, hPQ⟩
  have hmul : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℤ) (Y : Matrix (Fin b) (Fin c) ℤ),
      (X * Y).map (Int.castRingHom (ZMod d)) =
        X.map (Int.castRingHom (ZMod d)) * Y.map (Int.castRingHom (ZMod d)) := by
    intro _ _ _ X Y
    ext i j
    simp [Matrix.mul_apply]
  have hB : B.map (Int.castRingHom (ZMod d)) = (P * A * Q).map (Int.castRingHom (ZMod d)) := by
    ext i j
    simp only [Matrix.map_apply, eq_intCast]
    have hij : ((P * A * Q - B) i j : ZMod d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).2 (hPQ i j)
    simp only [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at hij
    exact hij.symm
  have hle₁ : LinearMap.range (Matrix.mulVecLin ((P * A)ᵀ.map (Int.castRingHom (ZMod d)))) ≤
      LinearMap.range (Matrix.mulVecLin (Aᵀ.map (Int.castRingHom (ZMod d)))) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(Pᵀ.map (Int.castRingHom (ZMod d))).mulVec v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.transpose_mul, hmul, Matrix.mulVec_mulVec]
  have hle₂ : LinearMap.range (Matrix.mulVecLin (B.map (Int.castRingHom (ZMod d)))) ≤
      LinearMap.range (Matrix.mulVecLin ((P * A).map (Int.castRingHom (ZMod d)))) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(Q.map (Int.castRingHom (ZMod d))).mulVec v, ?_⟩
    simp only [Matrix.mulVecLin_apply, hB, hmul, Matrix.mulVec_mulVec]
  let f₁ : RightGroupMod d (P * A) →+ RightGroupMod d A :=
    (Submodule.factor hle₁).toAddMonoidHom
  have hf₁ : Function.Surjective f₁ := Submodule.factor_surjective hle₁
  let f₂ : LeftGroupMod d B →+ LeftGroupMod d (P * A) :=
    (Submodule.factor hle₂).toAddMonoidHom
  have hf₂ : Function.Surjective f₂ := Submodule.factor_surjective hle₂
  obtain ⟨eB⟩ := rightGroupMod_equiv_leftGroupMod_prod d B hmn
  obtain ⟨ePA⟩ := rightGroupMod_equiv_leftGroupMod_prod d (P * A) hmn
  let mid : LeftGroupMod d B × (Fin (n - m) → ZMod d) →+
      LeftGroupMod d (P * A) × (Fin (n - m) → ZMod d) :=
    AddMonoidHom.prodMap f₂ (AddMonoidHom.id _)
  refine ⟨f₁.comp (ePA.symm.toAddMonoidHom.comp (mid.comp eB.toAddMonoidHom)), ?_⟩
  change Function.Surjective (⇑f₁ ∘ ⇑ePA.symm ∘ Prod.map ⇑f₂ id ∘ ⇑eB)
  exact hf₁.comp (ePA.symm.surjective.comp
    ((hf₂.prodMap Function.surjective_id).comp eB.surjective))

/-- Frobenius's Relative Containment Theorem modulo `d` (Shoda 1930, p. 219):
`A` is relatively contained in `B` modulo `d` iff
`gcd(e_k(A), d) ∣ gcd(e_k(B), d)` for all `k`. -/
public theorem frobenius_relative_containment_theorem {m n : ℕ} (d : ℕ)
    (A B : Matrix (Fin m) (Fin n) ℤ) :
    MatrixContainedMod d A B ↔
      ∀ k, Nat.gcd (invariantFactor A k) d ∣ Nat.gcd (invariantFactor B k) d := by
  constructor
  · have nec : ∀ {m' n' : ℕ} (A' B' : Matrix (Fin m') (Fin n') ℤ),
        m' ≤ n' → MatrixContainedMod d A' B' →
        ∀ k, Nat.gcd (invariantFactor A' k) d ∣ Nat.gcd (invariantFactor B' k) d := by
      intro m' n' A' B' hmn h
      obtain ⟨f, hf⟩ := surjective_rightGroupMod_of_containedMod d hmn h
      obtain ⟨eA⟩ := rightGroupMod_equiv_pi_zmod d A'
      obtain ⟨eB⟩ := rightGroupMod_equiv_pi_zmod d B'
      let g : (∀ j : Fin n', ZMod (Nat.gcd (invariantFactor B' j.val) d)) →+
          (∀ j : Fin n', ZMod (Nat.gcd (invariantFactor A' j.val) d)) :=
        eA.toAddMonoidHom.comp (f.comp eB.symm.toAddMonoidHom)
      have hg : Function.Surjective g :=
        eA.surjective.comp (hf.comp eB.symm.surjective)
      have hdvd := dvd_of_surjective_pi_zmod
        (fun i j hij => Nat.dvd_gcd
          (dvd_trans (Nat.gcd_dvd_left _ _) (invariantFactor_dvd A' hij))
          (Nat.gcd_dvd_right _ _))
        (fun i j hij => Nat.dvd_gcd
          (dvd_trans (Nat.gcd_dvd_left _ _) (invariantFactor_dvd B' hij))
          (Nat.gcd_dvd_right _ _))
        g hg
      intro k
      by_cases hk : k < n'
      · exact hdvd ⟨k, hk⟩
      · have hle : min m' n' ≤ k := le_trans (min_le_right m' n') (Nat.le_of_not_lt hk)
        rw [invariantFactor_eq_zero_of_ge A' hle, invariantFactor_eq_zero_of_ge B' hle]
    intro h
    by_cases hmn : m ≤ n
    · exact nec A B hmn h
    · have hnm : n ≤ m := Nat.le_of_not_ge hmn
      have hT : MatrixContainedMod d Aᵀ Bᵀ := by
        rcases h with ⟨P, Q, hPQ⟩
        refine ⟨Qᵀ, Pᵀ, fun i j => ?_⟩
        have hEq : Qᵀ * Aᵀ * Pᵀ - Bᵀ = (P * A * Q - B)ᵀ := by
          simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hEq, Matrix.transpose_apply]
        exact hPQ j i
      intro k
      simpa only [invariantFactor_transpose] using nec Aᵀ Bᵀ hnm hT k
  · intro hdvd
    obtain ⟨P₁, Q₁, _, _, hA⟩ := smith_normal_form_canonical A
    obtain ⟨P₂, Q₂, _, _, hB⟩ := matrixUnimodularEquiv_symm (smith_normal_form_canonical B)
    let u : Fin m → ℤ := fun i =>
      Nat.gcdA (invariantFactor A i.val) d *
        ((invariantFactor B i.val / Nat.gcd (invariantFactor A i.val) d : ℕ) : ℤ)
    let D : Matrix (Fin m) (Fin m) ℤ := Matrix.diagonal u
    let M : Matrix (Fin m) (Fin n) ℤ :=
      D * diagRect m n (invariantFactor A) - diagRect m n (invariantFactor B)
    have hM : ∀ i j, (d : ℤ) ∣ M i j := by
      intro i j
      simp only [M, D, Matrix.sub_apply, Matrix.diagonal_mul]
      by_cases hij : i.val = j.val
      · rw [diagRect_apply_same _ hij, diagRect_apply_same _ hij]
        have hgb : Nat.gcd (invariantFactor A i.val) d ∣ invariantFactor B i.val :=
          dvd_trans (hdvd i.val) (Nat.gcd_dvd_left _ _)
        have hmul : (Nat.gcd (invariantFactor A i.val) d : ℤ) *
            ((invariantFactor B i.val / Nat.gcd (invariantFactor A i.val) d : ℕ) : ℤ) =
            (invariantFactor B i.val : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' hgb
        have hbez := Nat.gcd_eq_gcd_ab (invariantFactor A i.val) d
        refine ⟨-(Nat.gcdB (invariantFactor A i.val) d *
          ((invariantFactor B i.val / Nat.gcd (invariantFactor A i.val) d : ℕ) : ℤ)), ?_⟩
        dsimp only [u]
        rw [← hmul, hbez]
        ring
      · rw [diagRect_apply_ne _ hij, diagRect_apply_ne _ hij, mul_zero, sub_zero]
        exact dvd_zero _
    refine ⟨P₂ * D * P₁, Q₁ * Q₂, fun i j => ?_⟩
    have hEq : P₂ * D * P₁ * A * (Q₁ * Q₂) - B = P₂ * M * Q₂ := by
      have h1 : P₂ * D * P₁ * A * (Q₁ * Q₂) = P₂ * (D * diagRect m n (invariantFactor A)) * Q₂ := by
        rw [← hA]
        simp only [Matrix.mul_assoc]
      rw [h1, ← hB]
      simp only [M, Matrix.mul_sub, Matrix.sub_mul]
    rw [hEq]
    simp only [Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
    refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hM l k) _

/-- Frobenius's Relative Equivalence Theorem modulo `d` (Shoda 1930, p. 219):
`A` and `B` are relatively equivalent modulo `d` iff
`gcd(e_k(A), d) = gcd(e_k(B), d)` for all `k`. -/
public theorem frobenius_relative_equivalence_theorem {m n : ℕ} (d : ℕ)
    (A B : Matrix (Fin m) (Fin n) ℤ) :
    MatrixEquivMod d A B ↔
      ∀ k, Nat.gcd (invariantFactor A k) d = Nat.gcd (invariantFactor B k) d := by
  simp only [MatrixEquivMod, frobenius_relative_containment_theorem]
  constructor
  · rintro ⟨h1, h2⟩ k
    exact Nat.dvd_antisymm (h1 k) (h2 k)
  · intro h
    exact ⟨fun k => (h k).dvd, fun k => (h k).symm.dvd⟩

/-! ## Section 7: Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness: `diag(2, 3)` and `diag(1, 6)` are equivalent over `ℤ`,
`diag(2, 3)` is strictly contained in `diag(2, 12)`, and `diag(2, 12)` is not contained
in `diag(2, 3)`. -/
public theorem example_nonvacuous_containment_and_equiv :
    let A : Matrix (Fin 2) (Fin 2) ℤ :=
  !![2, 0; 0, 3]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 6]
    let C : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 12]
    MatrixEquiv A B ∧ MatrixContained A C ∧ ¬ MatrixContained C A := by
  intro A B C
  refine ⟨⟨⟨!![-1, 1; -3, 2], !![1, -3; 1, -2], ?_⟩,
           ⟨!![2, -1; 3, -1], !![-2, 3; -1, 1], ?_⟩⟩,
          ⟨!![1, 0; 0, 4], 1, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have hdvd : detDivisor C 2 ∣ detDivisor A 2 := detDivisor_dvd_of_contained h 2
    have h24 : 24 ∣ detDivisor C 2 := by
      rw [dvd_detDivisor_iff]
      intro f g
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply]
      generalize f 0 = i0; generalize f 1 = i1; generalize g 0 = j0; generalize g 1 = j1
      fin_cases i0 <;> fin_cases i1 <;> fin_cases j0 <;> fin_cases j1 <;>
        simp [C]
    have h6 : detDivisor A 2 ∣ 6 := by
      have hA := (dvd_detDivisor_iff A (detDivisor A 2)).mp dvd_rfl id id
      have hdet : (A.submatrix id id).det = 6 := by
        rw [Matrix.det_fin_two]
        simp [A]
      rw [hdet] at hA
      exact Int.ofNat_dvd.mp hA
    have h24_6 : 24 ∣ 6 := h24.trans (hdvd.trans h6)
    omega

/-- Non-collapse witness for `detDivisor`, `invariantFactor`, and `intMatrixRank` on both
a square matrix `diag(2, 3)` and a rectangular `2 × 3` matrix `diagRect 2 3 (2, 6)`. -/
public theorem example_nonvacuous_invariantFactor_and_rank :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 3]
    let dR : ℕ → ℕ := fun k => if k = 0 then 2 else if k = 1 then 6 else 0
    let R : Matrix (Fin 2) (Fin 3) ℤ := diagRect 2 3 dR
    detDivisor A 1 = 1 ∧ detDivisor A 2 = 6 ∧
    invariantFactor A 0 = 1 ∧ invariantFactor A 1 = 6 ∧ intMatrixRank A = 2 ∧
    invariantFactor R 0 = 2 ∧ invariantFactor R 1 = 6 ∧ intMatrixRank R = 2 := by
  intro A dR R
  let dB : ℕ → ℕ := fun k => if k = 0 then 1 else if k = 1 then 6 else 0
  have hdB_dvd : ∀ i j, i ≤ j → dB i ∣ dB j := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [dB] at hij ⊢
  have hdB_zero : ∀ i, min 2 2 ≤ i → dB i = 0 := by
    intro i hi
    rcases i with _ | _ | i <;> simp [dB] at hi ⊢
  have hdR_dvd : ∀ i j, i ≤ j → dR i ∣ dR j := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [dR] at hij ⊢
  have hdR_zero : ∀ i, min 2 3 ≤ i → dR i = 0 := by
    intro i hi
    rcases i with _ | _ | i <;> simp [dR] at hi ⊢
  have hAB : MatrixEquiv A (diagRect 2 2 dB) := by
    have hB_eq : !![1, 0; 0, 6] = diagRect 2 2 dB := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [dB]
    simpa only [hB_eq] using example_nonvacuous_containment_and_equiv.1
  have hinvA : ∀ k, invariantFactor A k = dB k := fun k => by
    rw [invariantFactor_eq_of_equiv hAB k, invariantFactor_diagRect hdB_dvd hdB_zero k]
  have hinvR : ∀ k, invariantFactor R k = dR k := fun k =>
    invariantFactor_diagRect hdR_dvd hdR_zero k
  have hdetA : ∀ k, detDivisor A k = ∏ i : Fin k, dB i.val := fun k => by
    rw [detDivisor_eq_of_equiv hAB k, detDivisor_diagRect hdB_dvd hdB_zero k]
  have hrankA : intMatrixRank A = 2 := by
    have hlt : 1 < intMatrixRank A :=
      (invariantFactor_ne_zero_iff_lt_rank A 1).mp (by simp [hinvA, dB])
    have hle : intMatrixRank A ≤ 2 := by
      by_contra h2
      have hne := (invariantFactor_ne_zero_iff_lt_rank A 2).mpr (by omega)
      exact hne (by simp [hinvA, dB])
    omega
  have hrankR : intMatrixRank R = 2 := by
    have hlt : 1 < intMatrixRank R :=
      (invariantFactor_ne_zero_iff_lt_rank R 1).mp (by simp [hinvR, dR])
    have hle : intMatrixRank R ≤ 2 := by
      by_contra h2
      have hne := (invariantFactor_ne_zero_iff_lt_rank R 2).mpr (by omega)
      exact hne (by simp [hinvR, dR])
    omega
  refine ⟨?_, ?_, hinvA 0, hinvA 1, hrankA, hinvR 0, hinvR 1, hrankR⟩
  · simp [hdetA, dB]
  · simp [hdetA, dB, Fin.prod_univ_two]

/-- Non-vacuous relative containment and equivalence witness modulo `4`:
`diag(2, 2)` and `diag(2, 6)` are relatively equivalent modulo `4` without being equivalent
over `ℤ`, while `diag(2, 2)` is strictly relatively contained in `diag(2, 4)` modulo `4`. -/
public theorem example_nonvacuous_relative_containment_mod :
    let dA : ℕ → ℕ := fun k => if k = 0 then 2 else if k = 1 then 2 else 0
    let dB : ℕ → ℕ := fun k => if k = 0 then 2 else if k = 1 then 4 else 0
    let dC : ℕ → ℕ := fun k => if k = 0 then 2 else if k = 1 then 6 else 0
    let A : Matrix (Fin 2) (Fin 2) ℤ := diagRect 2 2 dA
    let B : Matrix (Fin 2) (Fin 2) ℤ := diagRect 2 2 dB
    let C : Matrix (Fin 2) (Fin 2) ℤ := diagRect 2 2 dC
    MatrixEquivMod 4 A C ∧ ¬ MatrixEquiv A C ∧
    MatrixContainedMod 4 A B ∧ ¬ MatrixContainedMod 4 B A := by
  intro dA dB dC A B C
  have hdA_dvd : ∀ i j, i ≤ j → dA i ∣ dA j := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [dA] at hij ⊢
  have hdB_dvd : ∀ i j, i ≤ j → dB i ∣ dB j := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [dB] at hij ⊢
  have hdC_dvd : ∀ i j, i ≤ j → dC i ∣ dC j := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [dC] at hij ⊢
  have hzero : ∀ (f : ℕ → ℕ), (∀ k, k = 0 ∨ k = 1 ∨ f k = 0) →
      ∀ i, min 2 2 ≤ i → f i = 0 := by
    intro f hf i hi
    rcases hf i with rfl | rfl | h <;> simp_all
  have hinvA : ∀ k, invariantFactor A k = dA k :=
    invariantFactor_diagRect hdA_dvd (hzero dA fun k => by rcases k with _ | _ | k <;> simp [dA])
  have hinvB : ∀ k, invariantFactor B k = dB k :=
    invariantFactor_diagRect hdB_dvd (hzero dB fun k => by rcases k with _ | _ | k <;> simp [dB])
  have hinvC : ∀ k, invariantFactor C k = dC k :=
    invariantFactor_diagRect hdC_dvd (hzero dC fun k => by rcases k with _ | _ | k <;> simp [dC])
  refine ⟨⟨⟨1, 1, fun i j => ?_⟩, ⟨1, 1, fun i j => ?_⟩⟩, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [A, C, dA, dC]
  · fin_cases i <;> fin_cases j <;> simp [A, C, dA, dC]
  · intro h
    have h1 := (frobenius_equivalence_theorem A C).mp h 1
    simp [hinvA, hinvC, dA, dC] at h1
  · refine ⟨Matrix.diagonal ![1, 2], 1, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [A, B, dA, dB, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h1 := (frobenius_relative_containment_theorem 4 B A).mp h 1
    simp [hinvB, hinvA, dB, dA] at h1

end Papers.shoda_gruppentheoretischer_matrizen_1930
