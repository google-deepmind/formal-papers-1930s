/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.Tomography.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

public section

namespace Papers.kubota_satz_eiflaechen_1930

open Set Metric
open scoped Pointwise RealInnerProductSpace

/-- Three-dimensional Euclidean space `ℝ³`. -/
public abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An ovaloid / 3D convex body ("Eifläche"): a compact convex subset of `ℝ³`
with nonempty interior, extending Mathlib's `ConvexBody E3`. -/
public structure Ovaloid extends ConvexBody E3 where
  /-- The ovaloid has nonempty interior. -/
  nonempty_interior : (interior carrier).Nonempty

/-- Every ovaloid is compact. -/
public lemma Ovaloid.isCompact (K : Ovaloid) : IsCompact K.carrier :=
  K.toConvexBody.isCompact

/-- Every ovaloid is convex. -/
public lemma Ovaloid.convex (K : Ovaloid) : Convex ℝ K.carrier :=
  K.toConvexBody.convex

/-- Every ovaloid is nonempty. -/
public lemma Ovaloid.nonempty (K : Ovaloid) : K.carrier.Nonempty :=
  K.toConvexBody.nonempty

/-- Every ovaloid is closed. -/
public lemma Ovaloid.isClosed (K : Ovaloid) : IsClosed K.carrier :=
  K.toConvexBody.isCompact.isClosed

/-! ### Support function, supporting-plane distances, and width -/

/-- The support function `h_K(u) = sup_{x ∈ K} ⟨x, u⟩` of an ovaloid `K`. -/
public noncomputable def supportFun (K : Ovaloid) (u : E3) : ℝ :=
  K.toConvexBody.innerSupportFun u

/-- Definitional unfolding of `supportFun`. -/
public theorem supportFun_def (K : Ovaloid) (u : E3) :
    supportFun K u = K.toConvexBody.innerSupportFun u := by rfl

/-- The (scaled) distance `h_K(u) - ⟨O, u⟩` from a point `O` to the supporting plane of `K`
with outer normal `u`. For unit `u` and `O ∈ interior K`, this equals the Euclidean distance
`(O, E₁)` in Kubota (1930). -/
public noncomputable def supportDist (K : Ovaloid) (O u : E3) : ℝ :=
  supportFun K u - ⟪O, u⟫

/-- Definitional unfolding of `supportDist`. -/
public theorem supportDist_def (K : Ovaloid) (O u : E3) :
    supportDist K O u = supportFun K u - ⟪O, u⟫ := by rfl

/-- The (scaled) width `h_K(u) + h_K(-u)` of `K` in direction `u`. For unit `u`, this equals
the Euclidean distance `(E₁, E₂)` between the parallel supporting planes of `K` perpendicular
to `u`. -/
public noncomputable def width (K : Ovaloid) (u : E3) : ℝ :=
  K.toConvexBody.width (InnerProductSpace.toDual ℝ E3 u)

/-- Definitional unfolding of `width` in terms of `supportFun`. -/
public theorem width_def (K : Ovaloid) (u : E3) :
    width K u = supportFun K u + supportFun K (-u) := by
  simp only [width, ConvexBody.width_def, supportFun,
    ConvexBody.innerSupportFun_eq_supportFun_toDual, map_neg]

/-- Orthogonal projection of `x` onto the plane perpendicular to `v`. -/
public noncomputable def projPerp (v x : E3) : E3 :=
  (ℝ ∙ v)ᗮ.starProjection x

/-- Definitional unfolding of `projPerp`. -/
public theorem projPerp_def (v x : E3) :
    projPerp v x = (ℝ ∙ v)ᗮ.starProjection x := by rfl

/-- The cross-section ("Querschnitt") of the supporting cylinder ("Stützzylinder") of `K`
with generator direction `v`, obtained by orthogonal projection onto `v⊥`. -/
public noncomputable def cylinderCrossSection (K : Ovaloid) (v : E3) : Set E3 :=
  PaperLib.Convex.hyperplaneProj v K.carrier

/-- Definitional unfolding of `cylinderCrossSection`. -/
public theorem cylinderCrossSection_def (K : Ovaloid) (v : E3) :
    cylinderCrossSection K v = PaperLib.Convex.hyperplaneProj v K.carrier := by rfl

/-- Two subsets `A, B ⊆ ℝ³` are (positively) homothetic ("homothetisch") if there exist
`r > 0` and `a : E3` such that `B = {r • x + a | x ∈ A}`. -/
public abbrev IsHomothetic (A B : Set E3) : Prop :=
  PaperLib.Convex.IsHomotheticSet A B

/-- Characterization of `IsHomothetic`. -/
public theorem isHomothetic_iff (A B : Set E3) :
    IsHomothetic A B ↔ ∃ (r : ℝ) (a : E3), 0 < r ∧ B = (fun x => r • x + a) '' A := by
  dsimp [IsHomothetic]
  rw [PaperLib.Convex.isHomotheticSet_iff]
  constructor
  · rintro ⟨a, r, hr, hB⟩
    refine ⟨r, a, hr, ?_⟩
    rw [hB]
    ext y
    simp only [Set.mem_vadd_set, Set.mem_smul_set, Set.mem_image]
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, add_comm (r • x) a⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨r • x, ⟨x, hx, rfl⟩, add_comm a (r • x)⟩
  · rintro ⟨r, a, hr, hB⟩
    refine ⟨a, r, hr, ?_⟩
    rw [hB]
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨r • x, ⟨x, hx, rfl⟩, add_comm a (r • x)⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, add_comm (r • x) a⟩

/-! ### Relative geometry definitions (Kubota 1930, pp. 171–172) -/

/-- `P` is a relative center ("Relativmittelpunkt") of `L` with respect to `(K, O)`
(Kubota 1930, p. 171) if `P ∈ interior L` and for every direction `u`, the distances to
parallel supporting planes satisfy `(O, E₁) : (O, E₂) = (P, F₁) : (P, F₂)`. -/
public def IsRelativeCenter (K L : Ovaloid) (O P : E3) : Prop :=
  P ∈ interior L.carrier ∧
  ∀ u : E3, supportDist K O u * supportDist L P (-u) =
            supportDist K O (-u) * supportDist L P u

/-- Characterization of `IsRelativeCenter`. -/
public theorem isRelativeCenter_iff (K L : Ovaloid) (O P : E3) :
    IsRelativeCenter K L O P ↔
      P ∈ interior L.carrier ∧
      ∀ u : E3, supportDist K O u * supportDist L P (-u) =
                supportDist K O (-u) * supportDist L P u := by
  exact Iff.rfl

/-- `L` is a relative-center ovaloid ("Relativmittelpunktseifläche") with respect to `(K, O)`
(Kubota 1930, p. 171) if it has a relative center `P`. -/
public def HasRelativeCenter (K L : Ovaloid) (O : E3) : Prop :=
  ∃ P : E3, IsRelativeCenter K L O P

/-- Characterization of `HasRelativeCenter`. -/
public theorem hasRelativeCenter_iff (K L : Ovaloid) (O : E3) :
    HasRelativeCenter K L O ↔ ∃ P : E3, IsRelativeCenter K L O P := by
  exact Iff.rfl

/-- The cross-section of the supporting cylinder of `L` in direction `v` is a
relative-center curve ("Relativmittelpunktskurve") with respect to `(K, O)` (Kubota 1930,
p. 171) if there exists a relative-center line `q + ℝ • v` dividing every pair of parallel
supporting planes parallel to `v` in the same ratio as `O` does for `K`. -/
public def CylinderHasRelativeCenter (K L : Ovaloid) (O v : E3) : Prop :=
  ∃ q : E3, ∀ u : E3, ⟪u, v⟫ = 0 →
    supportDist K O u * supportDist L q (-u) =
    supportDist K O (-u) * supportDist L q u

/-- Characterization of `CylinderHasRelativeCenter`. -/
public theorem cylinderHasRelativeCenter_iff (K L : Ovaloid) (O v : E3) :
    CylinderHasRelativeCenter K L O v ↔
      ∃ q : E3, ∀ u : E3, ⟪u, v⟫ = 0 →
        supportDist K O u * supportDist L q (-u) =
        supportDist K O (-u) * supportDist L q u := by
  exact Iff.rfl

/-- `L` has constant relative width ("Eifläche konstanter Relativbreite") with respect to `K`
(Kubota 1930, p. 172) if the ratio of widths `(F₁, F₂) : (E₁, E₂)` is a positive constant
independent of direction. -/
public def HasConstRelWidth (K L : Ovaloid) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ u : E3, width L u = c * width K u

/-- Characterization of `HasConstRelWidth`. -/
public theorem hasConstRelWidth_iff (K L : Ovaloid) :
    HasConstRelWidth K L ↔ ∃ c : ℝ, 0 < c ∧ ∀ u : E3, width L u = c * width K u := by
  exact Iff.rfl

/-- The cross-section of the supporting cylinder of `L` in direction `v` has constant
relative width ("Eilinie konstanter Relativbreite") with respect to `K` (Kubota 1930, p. 172)
if the width ratio is a positive constant over all supporting planes parallel to `v`. -/
public def CylinderHasConstRelWidth (K L : Ovaloid) (v : E3) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ u : E3, ⟪u, v⟫ = 0 → width L u = c * width K u

/-- Characterization of `CylinderHasConstRelWidth`. -/
public theorem cylinderHasConstRelWidth_iff (K L : Ovaloid) (v : E3) :
    CylinderHasConstRelWidth K L v ↔
      ∃ c : ℝ, 0 < c ∧ ∀ u : E3, ⟪u, v⟫ = 0 → width L u = c * width K u := by
  exact Iff.rfl

/-! ### Basic properties of `supportFun`, `supportDist`, `width`, and `projPerp` -/

private lemma supportFun_attained (K : Ovaloid) (u : E3) :
    ∃ x ∈ K.carrier, ⟪x, u⟫ = supportFun K u :=
  K.toConvexBody.exists_mem_inner_eq_innerSupportFun u

private lemma le_supportFun (K : Ovaloid) {x : E3} (hx : x ∈ K.carrier) (u : E3) :
    ⟪x, u⟫ ≤ supportFun K u :=
  K.toConvexBody.inner_le_innerSupportFun u hx

private lemma supportFun_le_iff (K : Ovaloid) (u : E3) (c : ℝ) :
    supportFun K u ≤ c ↔ ∀ x ∈ K.carrier, ⟪x, u⟫ ≤ c :=
  K.toConvexBody.innerSupportFun_le_iff

@[simp]
private lemma supportFun_zero (K : Ovaloid) : supportFun K 0 = 0 :=
  K.toConvexBody.innerSupportFun_zero

private lemma supportDist_add_neg (K : Ovaloid) (O u : E3) :
    supportDist K O u + supportDist K O (-u) = width K u := by
  simp only [supportDist, width_def, inner_neg_right]
  ring

@[simp]
private lemma width_zero (K : Ovaloid) : width K 0 = 0 := by
  simp [width_def, supportFun_zero]

private lemma supportDist_pos_of_mem_interior (K : Ovaloid) {O : E3} (hO : O ∈ interior K.carrier)
    {u : E3} (hu : u ≠ 0) : 0 < supportDist K O u := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hO
  obtain ⟨ε, hε, hball⟩ := hO
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set t : ℝ := ε / (2 * ‖u‖)
  have ht : 0 < t := by positivity
  have hx : O + t • u ∈ K.carrier := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have hmul : t * ‖u‖ = ε / 2 := by
      dsimp [t]
      field_simp
    linarith
  have hle : ⟪O + t • u, u⟫ ≤ supportFun K u := le_supportFun K hx u
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < t * ‖u‖ ^ 2 := by positivity
  unfold supportDist
  linarith

private lemma width_pos (K : Ovaloid) {u : E3} (hu : u ≠ 0) : 0 < width K u := by
  obtain ⟨O, hO⟩ := K.nonempty_interior
  rw [← supportDist_add_neg K O u]
  exact add_pos (supportDist_pos_of_mem_interior K hO hu)
    (supportDist_pos_of_mem_interior K hO (neg_ne_zero.mpr hu))

private lemma subset_closure_interior (K : Ovaloid) :
    K.carrier ⊆ closure (interior K.carrier) := by
  intro x hx
  obtain ⟨x₀, hx₀⟩ := K.nonempty_interior
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
  obtain ⟨δ, hδ, hball⟩ := hx₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t : ℝ := min (1 / 2) (ε / (2 * (‖x - x₀‖ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨(1 - t) • x + t • x₀, ?_, ?_⟩
  · refine mem_interior.mpr
      ⟨ball ((1 - t) • x + t • x₀) (t * δ), ?_, isOpen_ball, mem_ball_self (by positivity)⟩
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    set w : E3 := x₀ + t⁻¹ • (z - ((1 - t) • x + t • x₀))
    have hw : w ∈ K.carrier := by
      apply hball
      rw [mem_ball, dist_eq_norm]
      have hwsub : w - x₀ = t⁻¹ • (z - ((1 - t) • x + t • x₀)) := by simp [w]
      rw [hwsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
      calc
        t⁻¹ * ‖z - ((1 - t) • x + t • x₀)‖ < t⁻¹ * (t * δ) := by gcongr
        _ = δ := by field_simp
    have hz_eq : (1 - t) • x + t • w = z := by
      simp only [w, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      abel_nf
    rw [← hz_eq]
    exact K.convex hx hw (by linarith) ht0.le (by ring)
  · rw [dist_eq_norm]
    have hsub : x - ((1 - t) • x + t • x₀) = t • (x - x₀) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have ht_le : t ≤ ε / (2 * (‖x - x₀‖ + 1)) := min_le_right _ _
    calc
      t * ‖x - x₀‖ ≤ ε / (2 * (‖x - x₀‖ + 1)) * ‖x - x₀‖ := by gcongr
      _ < ε := by
        have hpos : 0 < 2 * (‖x - x₀‖ + 1) := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
        nlinarith [norm_nonneg (x - x₀)]

private lemma mem_interior_of_forall_supportDist_pos (K : Ovaloid) (P : E3)
    (h : ∀ u : E3, u ≠ 0 → 0 < supportDist K P u) : P ∈ interior K.carrier := by
  by_contra hP
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point K.convex.interior isOpen_interior hP
  set u := (InnerProductSpace.toDual ℝ E3).symm f
  have hfu : ∀ x : E3, f x = ⟪x, u⟫ := fun x => by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hu : u ≠ 0 := by
    intro hu0
    obtain ⟨O, hO⟩ := K.nonempty_interior
    have hlt := hf O hO
    rw [hfu O, hfu P, hu0, inner_zero_right, inner_zero_right] at hlt
    exact lt_irrefl 0 hlt
  have hle : supportFun K u ≤ ⟪P, u⟫ := by
    rw [supportFun_le_iff]
    intro x hx
    have hx' : x ∈ closure (interior K.carrier) := subset_closure_interior K hx
    have hclosed : IsClosed {y : E3 | f y ≤ f P} := isClosed_le f.continuous continuous_const
    have hsub : interior K.carrier ⊆ {y : E3 | f y ≤ f P} := fun a ha => (hf a ha).le
    have hfx : f x ≤ f P := closure_minimal hsub hclosed hx'
    rwa [← hfu x, ← hfu P]
  have hpos := h u hu
  simp only [supportDist] at hpos
  linarith

private lemma eq_of_supportFun_eq (K L : Ovaloid)
    (h : ∀ u : E3, supportFun K u = supportFun L u) : K.carrier = L.carrier := by
  have hcb : K.toConvexBody = L.toConvexBody := by
    apply le_antisymm
    · rw [PaperLib.ConvexBody.le_iff_forall_innerSupportFun_le]
      exact fun u => (h u).le
    · rw [PaperLib.ConvexBody.le_iff_forall_innerSupportFun_le]
      exact fun u => (h u).symm.le
  exact congrArg (fun C : ConvexBody E3 => (C : Set E3)) hcb

/-- Scaling and translating an ovaloid by `r > 0` and `a : E3` yields an ovaloid. -/
public noncomputable def homotheticOvaloid (K : Ovaloid) (r : ℝ) (hr : 0 < r) (a : E3) :
    Ovaloid :=
  have hhom : IsHomothetic K.carrier ((fun x => r • x + a) '' K.carrier) :=
    (isHomothetic_iff _ _).mpr ⟨r, a, hr, rfl⟩
  { carrier := (fun x => r • x + a) '' K.carrier
    isCompact' := hhom.isCompact K.isCompact
    convex' := hhom.convex K.convex
    nonempty' := hhom.nonempty K.nonempty
    nonempty_interior := hhom.nonempty_interior K.nonempty_interior }

/-- Carrier characterization of `homotheticOvaloid`. -/
public theorem homotheticOvaloid_def (K : Ovaloid) (r : ℝ) (hr : 0 < r) (a : E3) :
    (homotheticOvaloid K r hr a).carrier = (fun x => r • x + a) '' K.carrier := by rfl

private lemma supportFun_homotheticOvaloid (K : Ovaloid) (r : ℝ) (hr : 0 < r) (a u : E3) :
    supportFun (homotheticOvaloid K r hr a) u = r * supportFun K u + ⟪a, u⟫ := by
  apply le_antisymm
  · rw [supportFun_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [inner_add_left, real_inner_smul_left]
    have hle := le_supportFun K hx u
    nlinarith
  · obtain ⟨x, hx, hxu⟩ := supportFun_attained K u
    have hmem : r • x + a ∈ (homotheticOvaloid K r hr a).carrier := ⟨x, hx, rfl⟩
    have hle := le_supportFun (homotheticOvaloid K r hr a) hmem u
    rw [inner_add_left, real_inner_smul_left, hxu] at hle
    exact hle

private lemma inner_projPerp_of_inner_eq_zero {v x u : E3} (huv : ⟪u, v⟫ = 0) :
    ⟪projPerp v x, u⟫ = ⟪x, u⟫ := by
  have hu : u ∈ (ℝ ∙ v)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr huv
  have h : ⟪x - (ℝ ∙ v)ᗮ.starProjection x, u⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp ((ℝ ∙ v)ᗮ.sub_starProjection_mem_orthogonal x) u hu
  rw [inner_sub_left] at h
  dsimp [projPerp]
  linarith

private lemma supportFun_eq_sSup_cylinderCrossSection (K : Ovaloid) {v u : E3} (huv : ⟪u, v⟫ = 0) :
    sSup ((fun y : E3 => ⟪y, u⟫) '' cylinderCrossSection K v) = supportFun K u := by
  simp only [cylinderCrossSection, PaperLib.Convex.hyperplaneProj_def, supportFun,
    ConvexBody.innerSupportFun_def, Set.image_image]
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (inner_projPerp_of_inner_eq_zero huv).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, inner_projPerp_of_inner_eq_zero huv⟩

/-! ### 3D cross product and standard basis helpers -/

/-- The standard basis vector `eᵢ` in `ℝ³`. -/
private noncomputable def stdBasis (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- The 3D cross product on `E3`. -/
private def cross3 (a b : E3) : E3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))

private lemma inner_left_cross3 (a b : E3) : ⟪a, cross3 a b⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [cross3, star_trivial]
  exact dot_self_cross _ _

private lemma inner_right_cross3 (a b : E3) : ⟪b, cross3 a b⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [cross3, dot_cross_self]

private lemma inner_cross3_stdBasis (w v : E3) (i : Fin 3) :
    ⟪w, cross3 v (stdBasis i)⟫ = WithLp.ofLp (cross3 w v) i := by
  fin_cases i <;>
  simp [EuclideanSpace.inner_eq_star_dotProduct, cross3, stdBasis, cross_apply,
    dotProduct, Fin.sum_univ_three] <;>
  ring

private lemma exists_smul_eq_of_cross3_eq_zero {w v : E3} (hv : v ≠ 0) (h : cross3 w v = 0) :
    ∃ t : ℝ, w = t • v := by
  have h0 : WithLp.ofLp w 1 * WithLp.ofLp v 2 - WithLp.ofLp w 2 * WithLp.ofLp v 1 = 0 := by
    have := congr_arg (fun x : E3 => WithLp.ofLp x 0) h
    simpa [cross3, cross_apply] using this
  have h1 : WithLp.ofLp w 2 * WithLp.ofLp v 0 - WithLp.ofLp w 0 * WithLp.ofLp v 2 = 0 := by
    have := congr_arg (fun x : E3 => WithLp.ofLp x 1) h
    simpa [cross3, cross_apply] using this
  have h2 : WithLp.ofLp w 0 * WithLp.ofLp v 1 - WithLp.ofLp w 1 * WithLp.ofLp v 0 = 0 := by
    have := congr_arg (fun x : E3 => WithLp.ofLp x 2) h
    simpa [cross3, cross_apply] using this
  by_cases hv0 : WithLp.ofLp v 0 ≠ 0
  · refine ⟨WithLp.ofLp w 0 / WithLp.ofLp v 0, ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp <;> linarith
  · by_cases hv1 : WithLp.ofLp v 1 ≠ 0
    · refine ⟨WithLp.ofLp w 1 / WithLp.ofLp v 1, ?_⟩
      ext i
      fin_cases i <;> simp <;> field_simp <;> linarith
    · by_cases hv2 : WithLp.ofLp v 2 ≠ 0
      · refine ⟨WithLp.ofLp w 2 / WithLp.ofLp v 2, ?_⟩
        ext i
        fin_cases i <;> simp <;> field_simp <;> linarith
      · exfalso
        apply hv
        ext i
        fin_cases i <;> simp_all

private lemma exists_nonzero_perp (u : E3) : ∃ v : E3, v ≠ 0 ∧ ⟪u, v⟫ = 0 := by
  by_cases h0 : cross3 u (stdBasis 0) = 0
  · have hne0 : stdBasis 0 ≠ 0 := by
      intro h
      have := congr_arg (fun x : E3 => x 0) h
      simp [stdBasis] at this
    obtain ⟨t, ht⟩ := exists_smul_eq_of_cross3_eq_zero hne0 h0
    refine ⟨stdBasis 1, ?_, ?_⟩
    · intro h
      have := congr_arg (fun x : E3 => x 1) h
      simp [stdBasis] at this
    · rw [ht, inner_smul_left]
      simp [stdBasis, PiLp.inner_apply]
  · exact ⟨cross3 u (stdBasis 0), h0, inner_left_cross3 u (stdBasis 0)⟩

private lemma exists_nonzero_common_perp (u₁ u₂ : E3) :
    ∃ v : E3, v ≠ 0 ∧ ⟪u₁, v⟫ = 0 ∧ ⟪u₂, v⟫ = 0 := by
  by_cases h : cross3 u₁ u₂ ≠ 0
  · exact ⟨cross3 u₁ u₂, h, inner_left_cross3 u₁ u₂, inner_right_cross3 u₁ u₂⟩
  · push Not at h
    by_cases h2 : u₂ = 0
    · obtain ⟨v, hv, hv1⟩ := exists_nonzero_perp u₁
      exact ⟨v, hv, hv1, by simp [h2]⟩
    · obtain ⟨t, ht⟩ := exists_smul_eq_of_cross3_eq_zero h2 h
      obtain ⟨v, hv, hv2⟩ := exists_nonzero_perp u₂
      exact ⟨v, hv, by simp [ht, inner_smul_left, hv2], hv2⟩

/-! ### Hilfssatz 1: Relative-center cross-sections imply relative-center ovaloid -/

/-- Any two points satisfying the relative-center ratio for a direction `u ≠ 0` lie in the
same plane perpendicular to `u`. -/
private lemma inner_eq_of_relCenter_ratio (K L : Ovaloid) {O q₁ q₂ u : E3}
    (_hO : O ∈ interior K.carrier) (hu : u ≠ 0)
    (h₁ : supportDist K O u * supportDist L q₁ (-u) =
          supportDist K O (-u) * supportDist L q₁ u)
    (h₂ : supportDist K O u * supportDist L q₂ (-u) =
          supportDist K O (-u) * supportDist L q₂ u) :
    ⟪q₁, u⟫ = ⟪q₂, u⟫ := by
  have hw : width K u ≠ 0 := (width_pos K hu).ne'
  have hsum : supportDist K O u + supportDist K O (-u) = width K u :=
    supportDist_add_neg K O u
  have h₁' : supportDist K O u * (supportFun L (-u) + ⟪q₁, u⟫) =
      supportDist K O (-u) * (supportFun L u - ⟪q₁, u⟫) := by
    simpa only [supportDist, inner_neg_right, sub_neg_eq_add] using h₁
  have h₂' : supportDist K O u * (supportFun L (-u) + ⟪q₂, u⟫) =
      supportDist K O (-u) * (supportFun L u - ⟪q₂, u⟫) := by
    simpa only [supportDist, inner_neg_right, sub_neg_eq_add] using h₂
  have hmul : width K u * (⟪q₁, u⟫ - ⟪q₂, u⟫) = 0 := by
    rw [← hsum]
    linear_combination h₁' - h₂'
  have hsub : ⟪q₁, u⟫ - ⟪q₂, u⟫ = 0 := (mul_eq_zero.mp hmul).resolve_left hw
  linarith

/-- Shifting a point along `v` preserves the relative-center ratio for all normals `u ⊥ v`. -/
private lemma relCenter_ratio_shift (K L : Ovaloid) {O q v u : E3} (t : ℝ) (huv : ⟪u, v⟫ = 0)
    (h : supportDist K O u * supportDist L q (-u) =
         supportDist K O (-u) * supportDist L q u) :
    supportDist K O u * supportDist L (q + t • v) (-u) =
    supportDist K O (-u) * supportDist L (q + t • v) u := by
  have h1 : ⟪q + t • v, u⟫ = ⟪q, u⟫ := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm u v, huv]
    ring
  have h2 : ⟪q + t • v, -u⟫ = ⟪q, -u⟫ := by
    simp only [inner_neg_right, h1]
  simpa only [supportDist, h1, h2] using h

/-- **Concurrency of relative-center lines** (core synthetic step of Hilfssatz 1,
Kubota 1930, p. 172): if every supporting cylinder has a relative-center line, then all
relative-center lines pass through a single common point `P ∈ ℝ³`. -/
private lemma exists_common_point_relCenterLines (K L : Ovaloid) {O : E3}
    (hO : O ∈ interior K.carrier)
    (hcyl : ∀ v : E3, v ≠ 0 → CylinderHasRelativeCenter K L O v) :
    ∃ P : E3, ∀ u : E3,
      supportDist K O u * supportDist L P (-u) =
      supportDist K O (-u) * supportDist L P u := by
  have hstd_ne : ∀ i : Fin 3, stdBasis i ≠ 0 := by
    intro i h
    have h1 := congrArg (fun x : E3 => WithLp.ofLp x i) h
    simp [stdBasis] at h1
  have hinner_std : ∀ (x : E3) (i : Fin 3), ⟪x, stdBasis i⟫ = WithLp.ofLp x i := by
    intro x i
    simp [stdBasis, EuclideanSpace.inner_single_right]
  have hstd_orth : ∀ i j : Fin 3, i ≠ j → ⟪stdBasis i, stdBasis j⟫ = 0 := by
    intro i j hij
    rw [hinner_std]
    simp [stdBasis, hij.symm]
  obtain ⟨q₀, hq₀⟩ := hcyl (stdBasis 0) (hstd_ne 0)
  obtain ⟨q₁, hq₁⟩ := hcyl (stdBasis 1) (hstd_ne 1)
  obtain ⟨q₂, hq₂⟩ := hcyl (stdBasis 2) (hstd_ne 2)
  have h01 : WithLp.ofLp q₀ 2 = WithLp.ofLp q₁ 2 := by
    rw [← hinner_std, ← hinner_std]
    exact inner_eq_of_relCenter_ratio K L hO (hstd_ne 2)
      (hq₀ (stdBasis 2) (hstd_orth 2 0 (by decide)))
      (hq₁ (stdBasis 2) (hstd_orth 2 1 (by decide)))
  have h12 : WithLp.ofLp q₁ 0 = WithLp.ofLp q₂ 0 := by
    rw [← hinner_std, ← hinner_std]
    exact inner_eq_of_relCenter_ratio K L hO (hstd_ne 0)
      (hq₁ (stdBasis 0) (hstd_orth 0 1 (by decide)))
      (hq₂ (stdBasis 0) (hstd_orth 0 2 (by decide)))
  have h20 : WithLp.ofLp q₂ 1 = WithLp.ofLp q₀ 1 := by
    rw [← hinner_std, ← hinner_std]
    exact inner_eq_of_relCenter_ratio K L hO (hstd_ne 1)
      (hq₂ (stdBasis 1) (hstd_orth 1 2 (by decide)))
      (hq₀ (stdBasis 1) (hstd_orth 1 0 (by decide)))
  let P : E3 := WithLp.toLp 2 ![WithLp.ofLp q₁ 0, WithLp.ofLp q₂ 1, WithLp.ofLp q₀ 2]
  have hP0 : P = q₀ + (WithLp.ofLp P 0 - WithLp.ofLp q₀ 0) • stdBasis 0 := by
    ext i
    fin_cases i <;> simp [P, stdBasis, h20]
  have hP1 : P = q₁ + (WithLp.ofLp P 1 - WithLp.ofLp q₁ 1) • stdBasis 1 := by
    ext i
    fin_cases i <;> simp [P, stdBasis, h01]
  have hP2 : P = q₂ + (WithLp.ofLp P 2 - WithLp.ofLp q₂ 2) • stdBasis 2 := by
    ext i
    fin_cases i <;> simp [P, stdBasis, h12]
  have hP_axis : ∀ (i : Fin 3) (u : E3), ⟪u, stdBasis i⟫ = 0 →
      supportDist K O u * supportDist L P (-u) =
      supportDist K O (-u) * supportDist L P u := by
    intro i u hu
    fin_cases i
    · rw [hP0]
      exact relCenter_ratio_shift K L _ hu (hq₀ u hu)
    · rw [hP1]
      exact relCenter_ratio_shift K L _ hu (hq₁ u hu)
    · rw [hP2]
      exact relCenter_ratio_shift K L _ hu (hq₂ u hu)
  refine ⟨P, fun u => ?_⟩
  obtain ⟨v, hv, huv⟩ := exists_nonzero_perp u
  obtain ⟨q, hq⟩ := hcyl v hv
  have hcross : cross3 (P - q) v = 0 := by
    ext i
    change WithLp.ofLp (cross3 (P - q) v) i = 0
    rw [← inner_cross3_stdBasis, inner_sub_left, sub_eq_zero]
    by_cases hw : cross3 v (stdBasis i) = 0
    · simp [hw]
    · have hw_v : ⟪cross3 v (stdBasis i), v⟫ = 0 := by
        rw [real_inner_comm]
        exact inner_left_cross3 v (stdBasis i)
      have hw_i : ⟪cross3 v (stdBasis i), stdBasis i⟫ = 0 := by
        rw [real_inner_comm]
        exact inner_right_cross3 v (stdBasis i)
      exact inner_eq_of_relCenter_ratio K L hO hw (hP_axis i _ hw_i) (hq _ hw_v)
  obtain ⟨t, ht⟩ := exists_smul_eq_of_cross3_eq_zero hv hcross
  have hPq : P = q + t • v := eq_add_of_sub_eq' ht
  rw [hPq]
  exact relCenter_ratio_shift K L t huv (hq u huv)

/-- A point satisfying the relative-center ratio for every direction automatically lies in
the interior of `L`. -/
private lemma mem_interior_of_relCenter_ratio (K L : Ovaloid) {O P : E3}
    (hO : O ∈ interior K.carrier)
    (hP : ∀ u : E3, supportDist K O u * supportDist L P (-u) =
                    supportDist K O (-u) * supportDist L P u) :
    P ∈ interior L.carrier := by
  refine mem_interior_of_forall_supportDist_pos L P fun u hu => ?_
  have hwK : 0 < width K u := width_pos K hu
  have hwL : 0 < width L u := width_pos L hu
  have hdK : 0 < supportDist K O u := supportDist_pos_of_mem_interior K hO hu
  have heq : width K u * supportDist L P u = supportDist K O u * width L u := by
    rw [← supportDist_add_neg K O u, ← supportDist_add_neg L P u]
    linarith [hP u]
  nlinarith

/-- **Hilfssatz 1** (Kubota 1930, p. 171): If for every generator direction `v ≠ 0`, the
cross-section of the supporting cylinder of `L` in direction `v` is a relative-center curve
with respect to `(K, O)`, then `L` is a relative-center ovaloid ("Relativmittelpunktseifläche")
with respect to `(K, O)`. -/
public theorem hilfssatz_1 (K L : Ovaloid) (O : E3) (hO : O ∈ interior K.carrier)
    (hcyl : ∀ v : E3, v ≠ 0 → CylinderHasRelativeCenter K L O v) :
    HasRelativeCenter K L O := by
  obtain ⟨P, hP⟩ := exists_common_point_relCenterLines K L hO hcyl
  exact ⟨P, mem_interior_of_relCenter_ratio K L hO hP, hP⟩

/-! ### Hilfssatz 2: Constant-relative-width cross-sections imply constant relative width -/

/-- **Hilfssatz 2** (Kubota 1930, p. 172): If `E` is a given plane (with nonzero normal `n`)
and for every generator direction `v ≠ 0` parallel to `E` (`⟪v, n⟫ = 0`), the cross-section
of the supporting cylinder of `L` in direction `v` has constant relative width with respect
to `K`, then `L` has constant relative width ("Eifläche konstanter Relativbreite") with
respect to `K`. -/
public theorem hilfssatz_2 (K L : Ovaloid) (n : E3) (hn : n ≠ 0)
    (hcyl : ∀ v : E3, v ≠ 0 → ⟪v, n⟫ = 0 → CylinderHasConstRelWidth K L v) :
    HasConstRelWidth K L := by
  have hKn : 0 < width K n := width_pos K hn
  have hLn : 0 < width L n := width_pos L hn
  refine ⟨width L n / width K n, div_pos hLn hKn, fun u => ?_⟩
  obtain ⟨v, hv, hnv, huv⟩ := exists_nonzero_common_perp n u
  obtain ⟨c, _, hc⟩ := hcyl v hv (by rw [real_inner_comm]; exact hnv)
  have hc_eq : c = width L n / width K n := by
    rw [hc n hnv, mul_div_cancel_right₀ c hKn.ne']
  rw [hc u huv, hc_eq]

/-! ### Main Theorem (Satz): Homothetic cylinder cross-sections imply homothety -/

/-- If the cross-sections of the supporting cylinders of `K` and `L` in direction `v` are
homothetic with ratio `r > 0` and translation `a`, then `h_L(u) = r * h_K(u) + ⟨a, u⟩`
for all `u ⊥ v`. -/
private lemma supportFun_eq_of_homothetic_crossSection (K L : Ovaloid) {v : E3}
    {r : ℝ} {a : E3} (hr : 0 < r)
    (h : cylinderCrossSection L v = (fun x => r • x + a) '' cylinderCrossSection K v)
    {u : E3} (huv : ⟪u, v⟫ = 0) :
    supportFun L u = r * supportFun K u + ⟪a, u⟫ := by
  simp only [cylinderCrossSection, PaperLib.Convex.hyperplaneProj_def] at h
  refine le_antisymm ?_ ?_
  · refine (supportFun_le_iff L u _).mpr fun y hy => ?_
    have hmem : projPerp v y ∈ (ℝ ∙ v)ᗮ.starProjection '' L.carrier := ⟨y, hy, rfl⟩
    rw [h] at hmem
    rcases hmem with ⟨_, ⟨x, hx, rfl⟩, hyz⟩
    have hle : ⟪x, u⟫ ≤ supportFun K u := le_supportFun K hx u
    calc
      ⟪y, u⟫ = ⟪projPerp v y, u⟫ := (inner_projPerp_of_inner_eq_zero huv).symm
      _ = ⟪r • projPerp v x + a, u⟫ := by rw [← hyz]; rfl
      _ = r * ⟪projPerp v x, u⟫ + ⟪a, u⟫ := by simp [inner_add_left, inner_smul_left]
      _ = r * ⟪x, u⟫ + ⟪a, u⟫ := by rw [inner_projPerp_of_inner_eq_zero huv]
      _ ≤ r * supportFun K u + ⟪a, u⟫ := by nlinarith
  · obtain ⟨x, hx, hxu⟩ := supportFun_attained K u
    have hmem : r • projPerp v x + a ∈ (ℝ ∙ v)ᗮ.starProjection '' L.carrier := by
      rw [h]
      exact ⟨projPerp v x, ⟨x, hx, rfl⟩, rfl⟩
    rcases hmem with ⟨y, hy, hyx⟩
    calc
      r * supportFun K u + ⟪a, u⟫ = r * ⟪x, u⟫ + ⟪a, u⟫ := by rw [hxu]
      _ = r * ⟪projPerp v x, u⟫ + ⟪a, u⟫ := by rw [inner_projPerp_of_inner_eq_zero huv]
      _ = ⟪r • projPerp v x + a, u⟫ := by simp [inner_add_left, inner_smul_left]
      _ = ⟪projPerp v y, u⟫ := by rw [← hyx]; rfl
      _ = ⟪y, u⟫ := inner_projPerp_of_inner_eq_zero huv
      _ ≤ supportFun L u := le_supportFun L hy u

/-- Homothetic cylinder cross-sections imply that the cross-section of `L` is a
relative-center curve with respect to `(K, O)`. -/
private lemma cylinderHasRelativeCenter_of_homothetic (K L : Ovaloid) (O v : E3)
    (h : IsHomothetic (cylinderCrossSection K v) (cylinderCrossSection L v)) :
    CylinderHasRelativeCenter K L O v := by
  obtain ⟨r, a, hr, hEq⟩ := (isHomothetic_iff _ _).mp h
  refine ⟨r • O + a, fun u huv => ?_⟩
  have h1 := supportFun_eq_of_homothetic_crossSection K L hr hEq huv
  have h2 := supportFun_eq_of_homothetic_crossSection K L hr hEq (u := -u) (by simp [huv])
  simp only [supportDist, h1, h2, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Homothetic cylinder cross-sections imply that the cross-section of `L` has constant
relative width with respect to `K`. -/
private lemma cylinderHasConstRelWidth_of_homothetic (K L : Ovaloid) (v : E3)
    (h : IsHomothetic (cylinderCrossSection K v) (cylinderCrossSection L v)) :
    CylinderHasConstRelWidth K L v := by
  obtain ⟨r, a, hr, hEq⟩ := (isHomothetic_iff _ _).mp h
  refine ⟨r, hr, fun u huv => ?_⟩
  have h1 := supportFun_eq_of_homothetic_crossSection K L hr hEq huv
  have h2 := supportFun_eq_of_homothetic_crossSection K L hr hEq
    (show ⟪-u, v⟫ = 0 by simp [huv])
  simp only [width_def, h1, h2, inner_neg_right]
  ring

/-- A relative-center ovaloid of constant relative width with respect to `(K, O)` is a
relative sphere ("Relativkugel"), hence homothetic to `K` (Kubota 1930, p. 172). -/
public theorem isHomothetic_of_relCenter_and_constRelWidth (K L : Ovaloid) (O : E3)
    (_hO : O ∈ interior K.carrier)
    (hrc : HasRelativeCenter K L O)
    (hcw : HasConstRelWidth K L) :
    IsHomothetic K.carrier L.carrier := by
  obtain ⟨P, _, hP⟩ := hrc
  obtain ⟨r, hr, hcw⟩ := hcw
  refine (isHomothetic_iff _ _).mpr ⟨r, P - r • O, hr, ?_⟩
  change L.carrier = (homotheticOvaloid K r hr (P - r • O)).carrier
  apply eq_of_supportFun_eq
  intro u
  rw [supportFun_homotheticOvaloid]
  have hdist : supportDist L P u = r * supportDist K O u := by
    by_cases hu : u = 0
    · subst hu
      simp [supportDist, supportFun_zero]
    · have hwK : 0 < width K u := width_pos K hu
      have h1 := supportDist_add_neg K O u
      have h2 := supportDist_add_neg L P u
      have h3 := hcw u
      have h4 := hP u
      have hmul : width K u * supportDist L P u = width K u * (r * supportDist K O u) := by
        calc width K u * supportDist L P u
            = (supportDist K O u + supportDist K O (-u)) * supportDist L P u := by rw [h1]
          _ = supportDist K O u * supportDist L P u + supportDist K O (-u) * supportDist L P u
              := by ring
          _ = supportDist K O u * supportDist L P u + supportDist K O u * supportDist L P (-u)
              := by rw [h4]
          _ = supportDist K O u * (supportDist L P u + supportDist L P (-u)) := by ring
          _ = supportDist K O u * width L u := by rw [h2]
          _ = supportDist K O u * (r * width K u) := by rw [h3]
          _ = width K u * (r * supportDist K O u) := by ring
      exact mul_left_cancel₀ hwK.ne' hmul
  simp only [supportDist] at hdist
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  linarith

/-- **Satz** (Kubota 1930, pp. 171–172; originally Nakajima 1930): If for every generator
direction `v ≠ 0`, the cross-sections of the supporting cylinders of two ovaloids `K` and `L`
with generators parallel to `v` are homothetic, then `K` and `L` are homothetic. -/
public theorem kubota_homothety_theorem (K L : Ovaloid)
    (h : ∀ v : E3, v ≠ 0 →
      IsHomothetic (cylinderCrossSection K v) (cylinderCrossSection L v)) :
    IsHomothetic K.carrier L.carrier := by
  obtain ⟨O, hO⟩ := K.nonempty_interior
  have hrc : HasRelativeCenter K L O :=
    hilfssatz_1 K L O hO (fun v hv => cylinderHasRelativeCenter_of_homothetic K L O v (h v hv))
  have hstd0 : stdBasis 0 ≠ 0 := by
    intro h0
    have := congr_arg (fun x : E3 => WithLp.ofLp x 0) h0
    simp [stdBasis] at this
  have hcw : HasConstRelWidth K L :=
    hilfssatz_2 K L (stdBasis 0) hstd0
      (fun v hv _ => cylinderHasConstRelWidth_of_homothetic K L v (h v hv))
  exact isHomothetic_of_relCenter_and_constRelWidth K L O hO hrc hcw

/-- Converse of `kubota_homothety_theorem`: homothetic ovaloids have homothetic supporting
cylinder cross-sections in every direction. -/
public theorem cylinderCrossSection_homothetic_of_homothetic (K L : Ovaloid)
    (h : IsHomothetic K.carrier L.carrier) (v : E3) :
    IsHomothetic (cylinderCrossSection K v) (cylinderCrossSection L v) := by
  rw [cylinderCrossSection_def, cylinderCrossSection_def,
    PaperLib.Convex.hyperplaneProj_def, PaperLib.Convex.hyperplaneProj_def]
  exact h.image_affineMap ((ℝ ∙ v)ᗮ.starProjection.toLinearMap.toAffineMap)

/-! ### Non-vacuity and non-collapse witnesses -/

private lemma closedBall_nonempty_interior (c : E3) (r : ℝ) (hr : 0 < r) :
    (interior (closedBall c r)).Nonempty :=
  ⟨c, mem_interior.mpr ⟨ball c r, ball_subset_closedBall, isOpen_ball, mem_ball_self hr⟩⟩

/-- The closed ball of positive radius in `ℝ³` is an ovaloid. -/
public noncomputable def ballOvaloid (c : E3) (r : ℝ) (hr : 0 < r) : Ovaloid where
  toConvexBody := ConvexBody.closedBall c r hr.le
  nonempty_interior := by
    change (interior (ConvexBody.closedBall c r hr.le : Set E3)).Nonempty
    rw [ConvexBody.coe_closedBall]
    exact closedBall_nonempty_interior c r hr

/-- Carrier characterization of `ballOvaloid`. -/
public theorem ballOvaloid_def (c : E3) (r : ℝ) (hr : 0 < r) :
    (ballOvaloid c r hr).carrier = closedBall c r :=
  ConvexBody.coe_closedBall c r hr.le

/-- Non-vacuity witness: there exist distinct ovaloids `K, L` (closed balls of radii `1` and `2`)
satisfying all hypotheses of `hilfssatz_1`, `hilfssatz_2`, and `kubota_homothety_theorem`. -/
public theorem exists_nontrivial_homothetic_ovaloids :
    ∃ (K L : Ovaloid), K.carrier ≠ L.carrier ∧
      (∀ v : E3, v ≠ 0 →
        IsHomothetic (cylinderCrossSection K v) (cylinderCrossSection L v)) ∧
      IsHomothetic K.carrier L.carrier := by
  let K : Ovaloid := ballOvaloid 0 1 one_pos
  let L : Ovaloid := ballOvaloid 0 2 two_pos
  have hKL : IsHomothetic K.carrier L.carrier := by
    refine (isHomothetic_iff _ _).mpr ⟨2, 0, two_pos, ?_⟩
    ext y
    simp only [K, L, ballOvaloid_def, mem_closedBall_zero_iff, mem_image, add_zero]
    constructor
    · intro hy
      refine ⟨(2⁻¹ : ℝ) • y, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith
      · rw [smul_smul]
        norm_num
    · rintro ⟨x, hx, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith
  refine ⟨K, L, ?_, fun v _ => cylinderCrossSection_homothetic_of_homothetic K L hKL v, hKL⟩
  intro hEq
  have hnorm : ‖(2 : ℝ) • stdBasis 0‖ = 2 := by
    simp [stdBasis, norm_smul]
  have hmem : (2 : ℝ) • stdBasis 0 ∈ L.carrier := by
    simp only [L, ballOvaloid_def, mem_closedBall_zero_iff, hnorm, le_refl]
  rw [← hEq] at hmem
  simp only [K, ballOvaloid_def, mem_closedBall_zero_iff, hnorm] at hmem
  norm_num at hmem

/-- Explicit non-vacuity and non-collapse witness for `hilfssatz_1`, `hilfssatz_2`, and the
geometric functions (`supportFun`, `supportDist`, `width`, `projPerp`) on distinct
ovaloids `K` and `L`. -/
public theorem exists_nontrivial_hilfssatz_witnesses :
    ∃ (K L : Ovaloid) (O n u v : E3),
      K.carrier ≠ L.carrier ∧
      O ∈ interior K.carrier ∧
      n ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧
      supportFun K u ≠ 0 ∧
      supportDist K O u ≠ 0 ∧
      width K u ≠ 0 ∧
      projPerp n v ≠ 0 ∧
      (∀ w : E3, w ≠ 0 → CylinderHasRelativeCenter K L O w) ∧
      HasRelativeCenter K L O ∧
      (∀ w : E3, w ≠ 0 → ⟪w, n⟫ = 0 → CylinderHasConstRelWidth K L w) ∧
      HasConstRelWidth K L := by
  let K : Ovaloid := ballOvaloid 0 1 one_pos
  let L : Ovaloid := ballOvaloid 0 2 two_pos
  let u : E3 := stdBasis 0
  let v : E3 := stdBasis 1
  have hu : u ≠ 0 := by
    intro h
    have := congr_arg (fun x : E3 => WithLp.ofLp x 0) h
    simp [u, stdBasis] at this
  have hv : v ≠ 0 := by
    intro h
    have := congr_arg (fun x : E3 => WithLp.ofLp x 1) h
    simp [v, stdBasis] at this
  have hO : (0 : E3) ∈ interior K.carrier := by
    rw [show K.carrier = closedBall 0 1 from ballOvaloid_def 0 1 one_pos]
    exact mem_interior.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, mem_ball_self one_pos⟩
  have hKL : IsHomothetic K.carrier L.carrier := by
    refine (isHomothetic_iff _ _).mpr ⟨2, 0, two_pos, ?_⟩
    ext y
    simp only [K, L, ballOvaloid_def, mem_closedBall_zero_iff, mem_image, add_zero]
    constructor
    · intro hy
      refine ⟨(2⁻¹ : ℝ) • y, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith
      · rw [smul_smul]
        norm_num
    · rintro ⟨x, hx, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith
  have hne : K.carrier ≠ L.carrier := by
    intro hEq
    have hnorm : ‖(2 : ℝ) • u‖ = 2 := by simp [u, stdBasis, norm_smul]
    have hmem : (2 : ℝ) • u ∈ L.carrier := by
      simp only [L, ballOvaloid_def, mem_closedBall_zero_iff, hnorm, le_refl]
    rw [← hEq] at hmem
    simp only [K, ballOvaloid_def, mem_closedBall_zero_iff, hnorm] at hmem
    norm_num at hmem
  have hsupp : supportFun K u = 1 := by
    apply le_antisymm
    · rw [supportFun_le_iff]
      intro x hx
      have hnorm_u : ‖u‖ = 1 := by simp [u, stdBasis]
      have hnorm_x : ‖x‖ ≤ 1 := by simpa [K, ballOvaloid_def, mem_closedBall_zero_iff] using hx
      calc
        ⟪x, u⟫ ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
        _ ≤ 1 * 1 := by gcongr; exact hnorm_u.le
        _ = 1 := one_mul 1
    · have hu_mem : u ∈ K.carrier := by
        simp [K, ballOvaloid_def, u, stdBasis]
      have hle := le_supportFun K hu_mem u
      have huu : ⟪u, u⟫ = 1 := by simp [u, stdBasis]
      linarith
  have hdist : supportDist K 0 u = 1 := by simp [supportDist, hsupp]
  have hw : width K u ≠ 0 := (width_pos K hu).ne'
  have hproj : projPerp u v ≠ 0 := by
    have huv : ⟪v, u⟫ = 0 := by simp [u, v, stdBasis, EuclideanSpace.inner_single_right]
    have hmem : v ∈ (ℝ ∙ u)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr huv
    have heq : projPerp u v = v := Submodule.starProjection_eq_self_iff.mpr hmem
    simpa [heq] using hv
  have hcyl1 : ∀ w : E3, w ≠ 0 → CylinderHasRelativeCenter K L 0 w :=
    fun w _ => cylinderHasRelativeCenter_of_homothetic K L 0 w
      (cylinderCrossSection_homothetic_of_homothetic K L hKL w)
  have hcyl2 : ∀ w : E3, w ≠ 0 → ⟪w, u⟫ = 0 → CylinderHasConstRelWidth K L w :=
    fun w _ _ => cylinderHasConstRelWidth_of_homothetic K L w
      (cylinderCrossSection_homothetic_of_homothetic K L hKL w)
  refine ⟨K, L, 0, u, u, v, hne, hO, hu, hu, hv, ?_, ?_, hw, hproj,
    hcyl1, hilfssatz_1 K L 0 hO hcyl1, hcyl2, hilfssatz_2 K L u hu hcyl2⟩
  · linarith
  · linarith

end Papers.kubota_satz_eiflaechen_1930
