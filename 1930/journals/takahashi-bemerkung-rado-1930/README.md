# Bemerkung zu einer Arbeit von Herrn Radó

> This formalization is of the published version of the paper (DOI `10.4099/jjm1924.7.0_161`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Shin-ichi Takahashi, *"Bemerkung zu einer Arbeit von Herrn Radó"* (*Japanese Journal of Mathematics*, Vol. 7 (1930), pp. 161–162; DOI: `10.4099/jjm1924.7.0_161`), originally published in German.

## Main Results

All declarations live in `Papers/takahashi_bemerkung_rado_1930/Main.lean` under `namespace Papers.takahashi_bemerkung_rado_1930`:

- **Satz** (pp. 161–162):
  - `takahashi_starlike_concentric_disks`: If `f : ℂ → ℂ` is holomorphic and injective on the open unit disk `ball (0 : ℂ) 1`, satisfies `f 0 = 0`, and maps `ball (0 : ℂ) 1` onto a set `StarConvex ℝ (0 : ℂ)` (starlike with respect to `0`), then `f '' ball (0 : ℂ) r` is `StarConvex ℝ (0 : ℂ)` for every `r ≤ 1`.
  - `takahashi_starlike_domain_concentric_disks`: Under the same hypotheses with `0 < r` and `r ≤ 1`, the image `f '' ball (0 : ℂ) r` is open, connected (a domain), and starlike with respect to `0`.
- **N.B.** normalization remark (p. 162):
  - `normalizeUnivalent_mem_classS`: Any univalent holomorphic `f` on `ball (0 : ℂ) 1` with `f 0 = 0` satisfies `deriv f 0 ≠ 0`, and `fun z => (deriv f 0)⁻¹ * f z` belongs to class $S$ (`Complex.IsSchlicht`).
  - `starConvex_image_iff_normalizeUnivalent` and `takahashi_starlike_classS`: Star-convexity with respect to `0` of `f '' ball (0 : ℂ) r` is invariant under normalization to `Complex.IsSchlicht`.
- **Non-vacuity witnesses**:
  - `id_mem_classS_and_starlike` and `mobiusExample_mem_classS_and_starlike` (`fun z : ℂ => z / (1 - z / 2)`, mapping `ball (0 : ℂ) 1` onto `ball (2 / 3 : ℂ) (4 / 3)`).

## Formalization Notes

- Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
- The paper's **Satz** is stated for concentric disks `|z| < r < 1` (`0 < r < 1`). `takahashi_starlike_concentric_disks` generalizes the radius condition to `r ≤ 1` (vacuously true for `r ≤ 0` and immediate at `r = 1`), while `takahashi_starlike_domain_concentric_disks` assumes `0 < r` and `r ≤ 1` so that `f '' ball (0 : ℂ) r` is nonempty and connected as well as open and starlike.
- The inverse function $F(w)$ on $S = f(\{|z| < 1\})$ used in Takahashi's proof is formalized via `Function.invFunOn f (ball (0 : ℂ) 1)` and proved holomorphic on `f '' ball (0 : ℂ) 1` (`differentiableOn_invFunOn_image`).
- Class $S$ in the **N.B.** section is modeled directly via `PaperLib`'s `Complex.IsSchlicht`.
- The paper's introductory mention of Study's convexity theorem / Radó (1929) and the **N.B.** reference to Marx (1929) (`0.64 ≤ R_s ≤ 1 / √2` for the starlikeness radius $R_s$ of class $S$) are historical and literature background remarks not proved in Takahashi's note and are not formalized separately.
