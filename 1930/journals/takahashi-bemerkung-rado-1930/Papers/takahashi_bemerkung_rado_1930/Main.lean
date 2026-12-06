/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Convex.Star

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic

/-!
# Bemerkung zu einer Arbeit von Herrn Radó (Shin-ichi Takahashi, 1930)

This module formalizes Shin-ichi Takahashi's 1930 note *Bemerkung zu einer Arbeit von Herrn Radó*,
which proves by an elementary application of Schwarz's lemma that if a univalent (injective
holomorphic) function `f` on the open unit disk `|z| < 1` with `f(0) = 0` maps the unit disk onto
a domain starlike with respect to `0`, then it maps every concentric disk `|z| < r < 1` onto a
domain starlike with respect to `0`.

We also formalize the normalization remark in the *N.B.* section concerning the class `S` of
univalent holomorphic functions on `|z| < 1` with `f(0) = 0` and `f'(0) = 1`, together with
concrete non-vacuity witnesses.
-/

public section

namespace Papers.takahashi_bemerkung_rado_1930

open Metric Set Topology

/-! ### Section 1: Univalent Holomorphic Functions and Holomorphic Inverse -/

/-- A function holomorphic on the open unit disk is analytic at every point of the open unit disk.
Auxiliary lemma supporting the proof of the **Satz**. -/
lemma analyticOnNhd_of_differentiableOn_ball (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  hf.analyticOnNhd isOpen_ball

/-- An injective function on a nonempty open ball in `ℂ` is not constant on that ball.
Auxiliary lemma supporting the open-mapping step in the **Satz**. -/
lemma not_const_on_ball_of_injOn (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hinj : InjOn f (ball c r)) :
    ¬ ∃ w : ℂ, ∀ z ∈ ball c r, f z = w := by
  rintro ⟨w, hw⟩
  have hc : c ∈ ball c r := mem_ball_self hr
  have hz : c + ((r / 2 : ℝ) : ℂ) ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hceq : c = c + ((r / 2 : ℝ) : ℂ) := hinj hc hz (by rw [hw c hc, hw _ hz])
  have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by simpa using hceq.symm
  have hr0 : r / 2 = 0 := Complex.ofReal_eq_zero.mp h0
  linarith

/-- Open mapping property for univalent holomorphic functions on the open unit disk:
every open subset `V ⊆ ball 0 1` has open image `f '' V`.
Auxiliary lemma supporting the proof of the **Satz**. -/
lemma isOpen_image_of_differentiableOn_injOn (f : ℂ → ℂ) (V : Set ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hinj : InjOn f (ball (0 : ℂ) 1))
    (hV_open : IsOpen V) (hV_sub : V ⊆ ball (0 : ℂ) 1) :
    IsOpen (f '' V) := by
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
    analyticOnNhd_of_differentiableOn_ball f hf
  rcases hf_an.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with hconst | hopen
  · exact absurd hconst (not_const_on_ball_of_injOn f 0 1 one_pos hinj)
  · exact hopen V hV_sub hV_open

/-- For `0 < r ≤ 1`, the image of `ball 0 r` under a holomorphic function on `ball 0 1`
is connected. Auxiliary lemma for the domain statement in the **Satz**. -/
lemma isConnected_image_of_differentiableOn (f : ℂ → ℂ) (r : ℝ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hr_pos : 0 < r) (hr_le : r ≤ 1) :
    IsConnected (f '' ball (0 : ℂ) r) :=
  ((convex_ball (0 : ℂ) r).isConnected (nonempty_ball.mpr hr_pos)).image f
    (hf.mono (ball_subset_ball hr_le)).continuousOn

/-- If `f` is injective on an open set `U` and maps every open subset of `U` to an open set, then
its set-theoretic inverse `Function.invFunOn f U` is continuous on `f '' U`.
Auxiliary lemma supporting the holomorphicity of the inverse `F` in the **Satz**. -/
lemma continuousOn_invFunOn_of_open_image (f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hinj : InjOn f U)
    (hopen : ∀ V, IsOpen V → V ⊆ U → IsOpen (f '' V)) :
    ContinuousOn (Function.invFunOn f U) (f '' U) := by
  rw [continuousOn_open_iff (hopen U hU Subset.rfl)]
  intro W hW
  have hset : f '' U ∩ Function.invFunOn f U ⁻¹' W = f '' (U ∩ W) := by
    ext w
    constructor
    · rintro ⟨⟨z, hzU, rfl⟩, hzW⟩
      exact ⟨Function.invFunOn f U (f z),
        ⟨Function.invFunOn_mem ⟨z, hzU, rfl⟩, hzW⟩,
        Function.invFunOn_eq ⟨z, hzU, rfl⟩⟩
    · rintro ⟨z, ⟨hzU, hzW⟩, rfl⟩
      refine ⟨⟨z, hzU, rfl⟩, ?_⟩
      have hinv : Function.invFunOn f U (f z) = z :=
        hinj (Function.invFunOn_mem ⟨z, hzU, rfl⟩) hzU (Function.invFunOn_eq ⟨z, hzU, rfl⟩)
      rw [mem_preimage, hinv]
      exact hzW
  rw [hset]
  exact hopen (U ∩ W) (hU.inter hW) inter_subset_left

/-- The derivative of a univalent holomorphic function on the open unit disk cannot vanish
identically on the disk. Auxiliary lemma for isolating zeros of `deriv f`. -/
lemma exists_deriv_ne_zero_on_ball (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hinj : InjOn f (ball (0 : ℂ) 1)) :
    ∃ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0 := by
  by_contra h
  push Not at h
  have hconst : ∀ z ∈ ball (0 : ℂ) 1, f z = f 0 := fun z hz =>
    (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero (hf.restrictScalars ℝ)
      (fun w hw => by
        have hda : DifferentiableAt ℂ f w := hf.differentiableAt (isOpen_ball.mem_nhds hw)
        have hhd : HasDerivAt f 0 w := h w hw ▸ hda.hasDerivAt
        have hhf : HasFDerivAt f (0 : ℂ →L[ℂ] ℂ) w := by simpa using hhd.hasFDerivAt
        have hhfR : HasFDerivAt f (0 : ℂ →L[ℝ] ℂ) w := by simpa using hhf.restrictScalars ℝ
        rw [fderivWithin_of_isOpen isOpen_ball hw, hhfR.fderiv])
      hz (mem_ball_self zero_lt_one)
  exact not_const_on_ball_of_injOn f 0 1 zero_lt_one hinj ⟨f 0, hconst⟩

/-- For a univalent holomorphic function `f` on `ball 0 1`, the zeros of `deriv f` are isolated:
around every `z₀ ∈ ball 0 1`, `deriv f z ≠ 0` on a punctured neighborhood of `z₀`.
Auxiliary lemma for proving holomorphicity of the inverse `F`. -/
lemma eventually_deriv_ne_zero_nhdsWithin (f : ℂ → ℂ) (z₀ : ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hinj : InjOn f (ball (0 : ℂ) 1))
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    ∀ᶠ z in 𝓝[≠] z₀, deriv f z ≠ 0 := by
  have hana : AnalyticOnNhd ℂ (deriv f) (ball (0 : ℂ) 1) :=
    (analyticOnNhd_of_differentiableOn_ball f hf).deriv
  rcases (hana z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    have hEq : EqOn (deriv f) 0 (ball (0 : ℂ) 1) :=
      hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hz₀ hzero
    obtain ⟨z, hz, hdz⟩ := exists_deriv_ne_zero_on_ball f hf hinj
    exact hdz (hEq hz)
  · exact hne

/-- At any point `z ∈ ball 0 1` where `deriv f z ≠ 0`, the inverse `Function.invFunOn f (ball 0 1)`
is complex-differentiable at `f z`. Auxiliary lemma for the holomorphicity of `F`. -/
lemma differentiableAt_invFunOn_of_deriv_ne_zero (f : ℂ → ℂ) (z : ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hinj : InjOn f (ball (0 : ℂ) 1))
    (hz : z ∈ ball (0 : ℂ) 1) (hderiv : deriv f z ≠ 0) :
    DifferentiableAt ℂ (Function.invFunOn f (ball (0 : ℂ) 1)) (f z) := by
  have hopen : IsOpen (f '' ball (0 : ℂ) 1) :=
    isOpen_image_of_differentiableOn_injOn f (ball 0 1) hf hinj isOpen_ball Subset.rfl
  have hnhds : f '' ball (0 : ℂ) 1 ∈ 𝓝 (f z) :=
    hopen.mem_nhds (mem_image_of_mem f hz)
  have hcont : ContinuousAt (Function.invFunOn f (ball (0 : ℂ) 1)) (f z) :=
    (continuousOn_invFunOn_of_open_image f (ball 0 1) isOpen_ball hinj
      (fun V hV hVsub => isOpen_image_of_differentiableOn_injOn f V hf hinj hV hVsub)).continuousAt
      hnhds
  have hgfz : Function.invFunOn f (ball (0 : ℂ) 1) (f z) = z :=
    hinj.leftInvOn_invFunOn hz
  have hderiv_at : HasDerivAt f (deriv f z) (Function.invFunOn f (ball (0 : ℂ) 1) (f z)) := by
    rw [hgfz]
    exact (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hfg : ∀ᶠ y in 𝓝 (f z), f (Function.invFunOn f (ball (0 : ℂ) 1) y) = y :=
    Filter.eventually_of_mem hnhds fun _ hy => Function.invFunOn_eq hy
  exact (HasDerivAt.of_local_left_inverse hcont hderiv_at hderiv hfg).differentiableAt

/-- The inverse function `F = Function.invFunOn f (ball 0 1)` of a univalent holomorphic function
`f` on the open unit disk is holomorphic on `f '' ball 0 1`.
Key analytic ingredient for the inverse function `F(w)` in Takahashi's **Satz**. -/
lemma differentiableOn_invFunOn_image (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hinj : InjOn f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (Function.invFunOn f (ball (0 : ℂ) 1)) (f '' ball (0 : ℂ) 1) := by
  have hopen_img : IsOpen (f '' ball (0 : ℂ) 1) :=
    isOpen_image_of_differentiableOn_injOn f (ball (0 : ℂ) 1) hf hinj isOpen_ball Subset.rfl
  have hcont : ContinuousOn (Function.invFunOn f (ball (0 : ℂ) 1)) (f '' ball (0 : ℂ) 1) :=
    continuousOn_invFunOn_of_open_image f (ball (0 : ℂ) 1) isOpen_ball hinj
      (fun V hV hVsub => isOpen_image_of_differentiableOn_injOn f V hf hinj hV hVsub)
  rintro w₀ ⟨z₀, hz₀, rfl⟩
  obtain ⟨ε, hε_pos, hε⟩ :=
    Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (eventually_deriv_ne_zero_nhdsWithin f z₀ hf hinj hz₀))
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz₀)
  set δ := min ε ε₁
  have hδ_pos : 0 < δ := lt_min hε_pos hε₁_pos
  have hδ_sub : ball z₀ δ ⊆ ball (0 : ℂ) 1 :=
    (ball_subset_ball (min_le_right ε ε₁)).trans hε₁_sub
  set V := f '' ball z₀ δ
  have hV_open : IsOpen V :=
    isOpen_image_of_differentiableOn_injOn f (ball z₀ δ) hf hinj isOpen_ball hδ_sub
  have hV_nhds : V ∈ 𝓝 (f z₀) := hV_open.mem_nhds ⟨z₀, mem_ball_self hδ_pos, rfl⟩
  have hdiff_punct :
      DifferentiableOn ℂ (Function.invFunOn f (ball (0 : ℂ) 1)) (V \ {f z₀}) := by
    rintro w ⟨⟨z, hz, rfl⟩, hw_ne⟩
    have hz_ne : z ≠ z₀ := fun h => hw_ne (by simp [h])
    have hderiv : deriv f z ≠ 0 :=
      hε (lt_of_lt_of_le (mem_ball.mp hz) (min_le_left ε ε₁)) hz_ne
    exact (differentiableAt_invFunOn_of_deriv_ne_zero f z hf hinj (hδ_sub hz)
      hderiv).differentiableWithinAt
  have hcont_at : ContinuousAt (Function.invFunOn f (ball (0 : ℂ) 1)) (f z₀) :=
    hcont.continuousAt (hopen_img.mem_nhds ⟨z₀, hz₀, rfl⟩)
  have hdiff_V : DifferentiableOn ℂ (Function.invFunOn f (ball (0 : ℂ) 1)) V :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hV_nhds).mp
      ⟨hdiff_punct, hcont_at⟩
  exact (hdiff_V.differentiableAt hV_nhds).differentiableWithinAt

/-- Every univalent holomorphic function on `ball 0 1` has non-vanishing derivative everywhere
on `ball 0 1`. Used in the **N.B.** normalization `f'(0) ≠ 0`. -/
lemma deriv_ne_zero_of_differentiableOn_injOn (f : ℂ → ℂ) (z : ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hinj : InjOn f (ball (0 : ℂ) 1))
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv f z ≠ 0 := by
  set F := Function.invFunOn f (ball (0 : ℂ) 1)
  have hopen : IsOpen (f '' ball (0 : ℂ) 1) :=
    isOpen_image_of_differentiableOn_injOn f (ball (0 : ℂ) 1) hf hinj isOpen_ball Subset.rfl
  have hF : DifferentiableAt ℂ F (f z) :=
    (differentiableOn_invFunOn_image f hf hinj).differentiableAt (hopen.mem_nhds ⟨z, hz, rfl⟩)
  have hfz : DifferentiableAt ℂ f z :=
    hf.differentiableAt (isOpen_ball.mem_nhds hz)
  have hcomp : HasDerivAt (F ∘ f) (deriv F (f z) * deriv f z) z :=
    hF.hasDerivAt.comp z hfz.hasDerivAt
  have hev : id =ᶠ[𝓝 z] F ∘ f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy =>
      (hinj.leftInvOn_invFunOn hy).symm
  have hid : HasDerivAt id (deriv F (f z) * deriv f z) z :=
    hcomp.congr_of_eventuallyEq hev
  have h_eq : deriv F (f z) * deriv f z = 1 :=
    hid.unique (hasDerivAt_id z)
  intro h0
  rw [h0, mul_zero] at h_eq
  exact zero_ne_one h_eq

/-! ### Section 2: Takahashi's Schwarz-Lemma Construction and Main Theorem (**Satz**) -/

/-- Takahashi's auxiliary function `ψ(z) = F(φ(z)) = F(ρ • f(z))` from the proof of the **Satz**,
where `F = Function.invFunOn f (ball 0 1)` is the inverse of `f` on `f '' ball 0 1`. -/
private noncomputable def takahashiAux (f : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  Function.invFunOn f (ball (0 : ℂ) 1) (ρ • f z)

/-- Takahashi's auxiliary function vanishes at the origin: `ψ(0) = 0`.
Auxiliary lemma in the proof of the **Satz**. -/
private lemma takahashiAux_zero (f : ℂ → ℂ) (ρ : ℝ)
    (hinj : InjOn f (ball (0 : ℂ) 1))
    (h0 : f 0 = 0) :
    takahashiAux f ρ 0 = 0 := by
  simp only [takahashiAux, h0, smul_zero]
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hex : ∃ a ∈ ball (0 : ℂ) 1, f a = 0 := ⟨0, h0_mem, h0⟩
  exact hinj (Function.invFunOn_mem hex) h0_mem ((Function.invFunOn_eq hex).trans h0.symm)

/-- For `0 ≤ ρ ≤ 1`, Takahashi's auxiliary function maps the open unit disk into itself.
Auxiliary lemma in the proof of the **Satz**. -/
private lemma takahashiAux_mapsTo_ball (f : ℂ → ℂ) (ρ : ℝ)
    (hstar : StarConvex ℝ (0 : ℂ) (f '' ball (0 : ℂ) 1))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    MapsTo (takahashiAux f ρ) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  exact Function.invFunOn_mem (starConvex_zero_iff.mp hstar (mem_image_of_mem f hz) hρ0 hρ1)

/-- For `0 ≤ ρ ≤ 1`, Takahashi's auxiliary function `ψ(z) = F(ρ • f(z))` is holomorphic on
the open unit disk `ball 0 1`. Auxiliary lemma in the proof of the **Satz**. -/
private lemma takahashiAux_differentiableOn (f : ℂ → ℂ) (ρ : ℝ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hinj : InjOn f (ball (0 : ℂ) 1))
    (hstar : StarConvex ℝ (0 : ℂ) (f '' ball (0 : ℂ) 1))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    DifferentiableOn ℂ (takahashiAux f ρ) (ball (0 : ℂ) 1) := by
  have hcomp : takahashiAux f ρ =
      Function.invFunOn f (ball (0 : ℂ) 1) ∘ fun z => (ρ : ℂ) * f z := by
    funext z
    simp [takahashiAux, Complex.real_smul]
  rw [hcomp]
  refine (differentiableOn_invFunOn_image f hf hinj).comp (hf.const_mul (ρ : ℂ)) ?_
  intro z hz
  have hmem := hstar (mem_image_of_mem f hz) (sub_nonneg.mpr hρ1) hρ0 (sub_add_cancel 1 ρ)
  simpa [Complex.real_smul] using hmem

/-- By Schwarz's lemma, Takahashi's auxiliary function satisfies `‖ψ(z)‖ ≤ ‖z‖` for all `|z| < 1`.
Corresponds to the inequality `|ψ(z)| ≤ |z|` in the proof of the **Satz**. -/
private lemma takahashiAux_norm_le (f : ℂ → ℂ) (ρ : ℝ) (z : ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hinj : InjOn f (ball (0 : ℂ) 1))
    (h0 : f 0 = 0)
    (hstar : StarConvex ℝ (0 : ℂ) (f '' ball (0 : ℂ) 1))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖takahashiAux f ρ z‖ ≤ ‖z‖ :=
  Complex.norm_le_norm_of_mapsTo_ball
    (takahashiAux_differentiableOn f ρ hf hinj hstar hρ0 hρ1)
    ((takahashiAux_mapsTo_ball f ρ hstar hρ0 hρ1).mono_right ball_subset_closedBall)
    (takahashiAux_zero f ρ hinj h0)
    (mem_ball_zero_iff.mp hz)

/-- Key inequality `|F(w₀')| < r` in the proof of Takahashi's **Satz**: for any `w₀ ∈ f '' ball 0 r`
and any `0 ≤ ρ ≤ 1`, the inverse image of `w₀' = ρ • w₀` lies in `ball 0 r`. -/
lemma takahashi_invFunOn_smul_norm_lt (f : ℂ → ℂ) (r ρ : ℝ) (w₀ : ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hinj : InjOn f (ball (0 : ℂ) 1))
    (h0 : f 0 = 0)
    (hstar : StarConvex ℝ (0 : ℂ) (f '' ball (0 : ℂ) 1))
    (hr_le : r ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hw₀ : w₀ ∈ f '' ball (0 : ℂ) r) :
    ‖Function.invFunOn f (ball (0 : ℂ) 1) (ρ • w₀)‖ < r := by
  rcases hw₀ with ⟨z₀, hz₀, rfl⟩
  have hz₀1 : z₀ ∈ ball (0 : ℂ) 1 := ball_subset_ball hr_le hz₀
  have hle : ‖takahashiAux f ρ z₀‖ ≤ ‖z₀‖ :=
    takahashiAux_norm_le f ρ z₀ hf hinj h0 hstar hρ0 hρ1 hz₀1
  have hlt : ‖z₀‖ < r := mem_ball_zero_iff.mp hz₀
  exact lt_of_le_of_lt hle hlt

/-- **Satz** (Takahashi, 1930): If `f` is univalent (holomorphic and injective) on the open unit
disk `|z| < 1` with `f(0) = 0` and maps `|z| < 1` onto a set starlike with respect to `0`, then
for every `r ≤ 1` (in particular every `0 < r < 1`) the concentric disk `|z| < r` is also mapped
onto a set starlike with respect to `0`. -/
theorem takahashi_starlike_concentric_disks (f : ℂ → ℂ) (r : ℝ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hinj : InjOn f (ball (0 : ℂ) 1))
    (h0 : f 0 = 0)
    (hstar : StarConvex ℝ (0 : ℂ) (f '' ball (0 : ℂ) 1))
    (hr_le : r ≤ 1) :
    StarConvex ℝ (0 : ℂ) (f '' ball (0 : ℂ) r) := by
  rw [starConvex_zero_iff]
  intro w₀ hw₀ ρ hρ0 hρ1
  have hw₀' : w₀ ∈ f '' ball (0 : ℂ) 1 :=
    Set.image_mono (Metric.ball_subset_ball hr_le) hw₀
  have hmem : ρ • w₀ ∈ f '' ball (0 : ℂ) 1 :=
    starConvex_zero_iff.mp hstar hw₀' hρ0 hρ1
  refine ⟨Function.invFunOn f (ball (0 : ℂ) 1) (ρ • w₀), ?_, Function.invFunOn_eq hmem⟩
  rw [mem_ball_zero_iff]
  exact takahashi_invFunOn_smul_norm_lt f r ρ w₀ hf hinj h0 hstar hr_le hρ0 hρ1 hw₀

/-- **Satz** (Takahashi, 1930 — full domain statement): Under the hypotheses of Takahashi's theorem,
for every `0 < r ≤ 1` (in particular every `0 < r < 1`) the image `f '' ball 0 r` is an open,
connected domain in `ℂ` that is starlike with respect to `0`. -/
theorem takahashi_starlike_domain_concentric_disks (f : ℂ → ℂ) (r : ℝ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hinj : InjOn f (ball (0 : ℂ) 1))
    (h0 : f 0 = 0)
    (hstar : StarConvex ℝ (0 : ℂ) (f '' ball (0 : ℂ) 1))
    (hr_pos : 0 < r) (hr_le : r ≤ 1) :
    IsOpen (f '' ball (0 : ℂ) r) ∧
      IsConnected (f '' ball (0 : ℂ) r) ∧
      StarConvex ℝ (0 : ℂ) (f '' ball (0 : ℂ) r) :=
  ⟨isOpen_image_of_differentiableOn_injOn f (ball (0 : ℂ) r) hf hinj isOpen_ball
      (Metric.ball_subset_ball hr_le),
    isConnected_image_of_differentiableOn f r hf hr_pos hr_le,
    takahashi_starlike_concentric_disks f r hf hinj h0 hstar hr_le⟩

/-! ### Section 3: Class `S` and Normalization Remark (**N.B.**) -/

/-- Multiplication by a nonzero complex scalar preserves star-convexity with respect to `0`.
Auxiliary lemma for the **N.B.** normalization remark. -/
lemma starConvex_zero_mul_image_iff (c : ℂ) (S : Set ℂ) (hc : c ≠ 0) :
    StarConvex ℝ (0 : ℂ) ((fun w => c * w) '' S) ↔ StarConvex ℝ (0 : ℂ) S := by
  simp only [starConvex_zero_iff]
  constructor
  · intro h x hx a ha0 ha1
    obtain ⟨y, hy, hy_eq⟩ := h ⟨x, hx, rfl⟩ ha0 ha1
    have hxy : y = a • x := mul_left_cancel₀ hc (by
      change c * y = a • (c * x) at hy_eq
      rw [hy_eq]
      simp only [Complex.real_smul]
      ring)
    exact hxy ▸ hy
  · intro h x hx a ha0 ha1
    obtain ⟨y, hy, hy_eq⟩ := hx
    refine ⟨a • y, h hy ha0 ha1, ?_⟩
    dsimp only at hy_eq ⊢
    rw [← hy_eq]
    simp only [Complex.real_smul]
    ring

/-- **N.B.** normalization (Takahashi, 1930): Any univalent holomorphic function `f` on `|z| < 1`
with `f(0) = 0` normalizes via `z ↦ (f'(0))⁻¹ * f(z)` to a function in class `S`
(`Complex.IsSchlicht`). -/
theorem normalizeUnivalent_mem_classS (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hinj : InjOn f (ball (0 : ℂ) 1))
    (h0 : f 0 = 0) :
    Complex.IsSchlicht (fun z => (deriv f 0)⁻¹ * f z) := by
  have hmem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hd0 : deriv f 0 ≠ 0 :=
    deriv_ne_zero_of_differentiableOn_injOn f 0 hf hinj hmem
  rw [Complex.isSchlicht_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hf.const_mul (deriv f 0)⁻¹
  · intro z₁ hz₁ z₂ hz₂ h
    simp only [mul_eq_mul_left_iff, inv_eq_zero, hd0, or_false] at h
    exact hinj hz₁ hz₂ h
  · simp only [h0, mul_zero]
  · have hf0 : DifferentiableAt ℂ f 0 := hf.differentiableAt (isOpen_ball.mem_nhds hmem)
    rw [deriv_const_mul _ hf0, inv_mul_cancel₀ hd0]

/-- **N.B.** equivalence (Takahashi, 1930): Starlikeness with respect to `0` of the image of any
concentric disk `|z| < r` under `f` is equivalent to starlikeness under its normalization
`z ↦ (f'(0))⁻¹ * f(z)` in `Complex.IsSchlicht`. -/
theorem starConvex_image_iff_normalizeUnivalent (f : ℂ → ℂ) (r : ℝ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hinj : InjOn f (ball (0 : ℂ) 1)) :
    StarConvex ℝ (0 : ℂ) (f '' ball (0 : ℂ) r) ↔
      StarConvex ℝ (0 : ℂ) ((fun z => (deriv f 0)⁻¹ * f z) '' ball (0 : ℂ) r) := by
  have h : (fun z => (deriv f 0)⁻¹ * f z) '' ball (0 : ℂ) r =
      (fun w => (deriv f 0)⁻¹ * w) '' (f '' ball (0 : ℂ) r) := by
    rw [← Set.image_comp]
    rfl
  rw [h]
  exact (starConvex_zero_mul_image_iff (deriv f 0)⁻¹ (f '' ball (0 : ℂ) r)
    (inv_ne_zero (deriv_ne_zero_of_differentiableOn_injOn f 0 hf hinj
      (mem_ball_self zero_lt_one)))).symm

/-- **Satz** specialized to the normalized class `S` (`Complex.IsSchlicht`) from the **N.B.**
section. -/
theorem takahashi_starlike_classS (f : ℂ → ℂ) (r : ℝ)
    (hfS : Complex.IsSchlicht f)
    (hstar : StarConvex ℝ (0 : ℂ) (f '' ball (0 : ℂ) 1))
    (hr_le : r ≤ 1) :
    StarConvex ℝ (0 : ℂ) (f '' ball (0 : ℂ) r) :=
  takahashi_starlike_concentric_disks f r
    hfS.differentiableOn hfS.injOn hfS.map_zero hstar hr_le

/-! ### Section 4: Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness: the identity function belongs to `Complex.IsSchlicht` and maps `ball 0 1`
onto a domain starlike with respect to `0`. -/
theorem id_mem_classS_and_starlike :
    Complex.IsSchlicht (id : ℂ → ℂ) ∧
      StarConvex ℝ (0 : ℂ) ((id : ℂ → ℂ) '' ball (0 : ℂ) 1) := by
  refine ⟨Complex.isSchlicht_id, ?_⟩
  rw [Set.image_id]
  exact (convex_ball (0 : ℂ) 1).starConvex (mem_ball_self zero_lt_one)

/-- The image of the open unit disk under `z ↦ z / (1 - z / 2)` is the open ball
`ball (2/3) (4/3)`. Auxiliary lemma for the nonlinear non-vacuity witness. -/
private lemma mobiusExample_image_ball :
    (fun z : ℂ => z / (1 - z / 2)) '' ball (0 : ℂ) 1 = ball ((2 : ℂ) / 3) (4 / 3) := by
  ext w
  simp only [mem_image, mem_ball, dist_zero_right, Complex.dist_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hden : 1 - z / 2 ≠ 0 := by
      intro h
      have hz2 : z = 2 := by linear_combination -2 * h
      rw [hz2] at hz
      norm_num at hz
    have hmob : z / (1 - z / 2) - 2 / 3 = (4 / 3 : ℂ) * ((z - 1 / 2) / (1 - z / 2)) := by
      apply mul_right_cancel₀ hden
      rw [sub_mul, div_mul_cancel₀ _ hden, mul_assoc, div_mul_cancel₀ _ hden]
      ring
    rw [hmob, norm_mul, norm_div, norm_div]
    have h43 : ‖(4 : ℂ)‖ / ‖(3 : ℂ)‖ = 4 / 3 := by norm_num
    rw [h43]
    have hsq : Complex.normSq (1 - z / 2) - Complex.normSq (z - 1 / 2) =
        (3 / 4 : ℝ) * (1 - Complex.normSq z) := by
      simp [Complex.normSq_apply]
      ring
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
    have hlt : ‖z - 1 / 2‖ < ‖1 - z / 2‖ := by
      have hzsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      nlinarith [norm_nonneg (z - 1 / 2), norm_nonneg (1 - z / 2)]
    have hpos : 0 < ‖1 - z / 2‖ := norm_pos_iff.mpr hden
    have hdiv : ‖z - 1 / 2‖ / ‖1 - z / 2‖ < 1 := (div_lt_one hpos).mpr hlt
    linarith
  · intro hw
    have hden : 1 + w / 2 ≠ 0 := by
      intro h
      have hw2 : w = -2 := by linear_combination 2 * h
      rw [hw2] at hw
      rw [show (-2 : ℂ) - 2 / 3 = ((-8 / 3 : ℝ) : ℂ) by norm_num, Complex.norm_real] at hw
      norm_num at hw
    refine ⟨w / (1 + w / 2), ?_, ?_⟩
    · rw [norm_div]
      have hsq : Complex.normSq (1 + w / 2) - Complex.normSq w =
          (3 / 4 : ℝ) * ((4 / 3 : ℝ) ^ 2 - Complex.normSq (w - 2 / 3)) := by
        simp [Complex.normSq_apply]
        ring
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
      have hlt : ‖w‖ < ‖1 + w / 2‖ := by
        have hwsq : ‖w - 2 / 3‖ ^ 2 < (4 / 3 : ℝ) ^ 2 := by
          nlinarith [norm_nonneg (w - 2 / 3)]
        nlinarith [norm_nonneg w, norm_nonneg (1 + w / 2)]
      exact (div_lt_one (norm_pos_iff.mpr hden)).mpr hlt
    · have hden' : 1 - w / (1 + w / 2) / 2 = (1 + w / 2)⁻¹ := by
        apply mul_right_cancel₀ hden
        rw [sub_mul, one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hden, inv_mul_cancel₀ hden]
        ring
      rw [hden', div_inv_eq_mul, div_mul_cancel₀ _ hden]

/-- Nonlinear non-vacuity witness: `z ↦ z / (1 - z / 2)` belongs to `Complex.IsSchlicht` and
maps the open unit disk onto a domain starlike with respect to `0`, nontrivially satisfying all
hypotheses of Takahashi's **Satz**. -/
theorem mobiusExample_mem_classS_and_starlike :
    Complex.IsSchlicht (fun z : ℂ => z / (1 - z / 2)) ∧
      StarConvex ℝ (0 : ℂ) ((fun z : ℂ => z / (1 - z / 2)) '' ball (0 : ℂ) 1) := by
  have hden : ∀ z ∈ ball (0 : ℂ) 1, (1 : ℂ) - z / 2 ≠ 0 := by
    intro z hz h
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz2 : z = 2 := by linear_combination -2 * h
    rw [hz2] at hz1
    norm_num at hz1
  refine ⟨Complex.isSchlicht_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) - w / 2) z :=
      (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const 2)
    exact (differentiableAt_id.div h1 (hden z hz)).differentiableWithinAt
  · intro z₁ hz₁ z₂ hz₂ hEq
    rw [div_eq_div_iff (hden z₁ hz₁) (hden z₂ hz₂)] at hEq
    linear_combination hEq
  · simp
  · have hd : HasDerivAt (fun z : ℂ => z / (1 - z / 2))
        ((1 * ((1 : ℂ) - 0 / 2) - 0 * (0 - 1 / 2)) / ((1 : ℂ) - 0 / 2) ^ 2) 0 := by
      have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) - w / 2) (0 - 1 / 2) 0 :=
        (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub ((hasDerivAt_id (0 : ℂ)).div_const 2)
      exact (hasDerivAt_id (0 : ℂ)).div h1 (by norm_num)
    rw [hd.deriv]
    norm_num
  · rw [mobiusExample_image_ball]
    refine (convex_ball ((2 : ℂ) / 3) (4 / 3)).starConvex ?_
    rw [mem_ball, dist_zero_left, norm_div]
    norm_num

end Papers.takahashi_bemerkung_rado_1930
