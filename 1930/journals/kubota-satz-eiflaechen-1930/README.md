# Ein synthetischer Beweis eines Satzes über Eiflächen

> This formalization is of the published version of the paper (DOI `10.4099/jjm1924.7.0_171`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tadahiko Kubota's 1930 paper
*"Ein synthetischer Beweis eines Satzes über Eiflächen"*
(*Japanese Journal of Mathematics*, Vol. 7, 1930, pp. 171–172;
DOI: `10.4099/jjm1924.7.0_171`, original language: German).

The formalization uses English Lean identifiers while preserving the original
numbered labels (`Hilfssatz 1`, `Hilfssatz 2`, `Satz`).

## Main Definitions

All definitions live in `namespace Papers.kubota_satz_eiflaechen_1930` inside
`Papers/kubota_satz_eiflaechen_1930/Main.lean`:

- `Ovaloid`: a compact convex subset of `ℝ³` (`E3 := EuclideanSpace ℝ (Fin 3)`)
  with nonempty interior (*Eifläche*, p. 171), extending Mathlib's `ConvexBody E3`.
- `supportFun`, `supportDist`, `width`: the support function `h_K(u)`
  (`ConvexBody.innerSupportFun`), signed distance `h_K(u) - ⟨O, u⟩` from `O`
  to the supporting plane with outer normal `u` (Euclidean distance `(O, Eᵢ)` for
  unit `u` and `O ∈ interior K`), and directional width `h_K(u) + h_K(-u)`
  (`ConvexBody.width`) (pp. 171–172).
- `projPerp`, `cylinderCrossSection`: orthogonal projection `(ℝ ∙ v)ᗮ.starProjection`
  onto `v⊥` and the cross-section (`PaperLib.Convex.hyperplaneProj`, *Querschnitt*)
  of the supporting cylinder (*Stützzylinder*) with generator direction `v` (p. 171).
- `IsHomothetic`: positive homothety (`PaperLib.Convex.IsHomotheticSet`,
  `B = (fun x => r • x + a) '' A` with `r > 0`, *homothetisch*, p. 171).
- `IsRelativeCenter`, `HasRelativeCenter`, `CylinderHasRelativeCenter`: relative
  center `P ∈ interior L` (*Relativmittelpunkt*, p. 171), relative-center
  ovaloid (*Relativmittelpunktseifläche*, p. 171), and supporting cylinder with
  relative-center cross-section (*Relativmittelpunktskurve* /
  *Relativmittelpunktslinie*, pp. 171–172).
- `HasConstRelWidth`, `CylinderHasConstRelWidth`: ovaloid and cylinder
  cross-section of constant relative width (*konstanter Relativbreite*,
  p. 172).

## Main Results

- `hilfssatz_1` (*Hilfssatz 1*, p. 171): if `O ∈ interior K.carrier` and for
  every generator direction `v ≠ 0` the supporting cylinder cross-section of `L`
  in direction `v` has a relative center with respect to `(K, O)`, then `L` is
  a relative-center ovaloid with respect to `(K, O)`.
- `hilfssatz_2` (*Hilfssatz 2*, p. 172): given a reference plane (specified by a
  nonzero normal `n : E3`), if for every generator direction `v ≠ 0` parallel to
  that plane (`⟪v, n⟫ = 0`) the supporting cylinder cross-section of `L` in
  direction `v` has constant relative width with respect to `K`, then `L` has
  constant relative width with respect to `K`.
- `isHomothetic_of_relCenter_and_constRelWidth` (p. 172): a relative-center
  ovaloid of constant relative width with respect to `(K, O)` is a relative
  sphere (*Relativkugel*) with respect to `K`, hence positively homothetic to `K`.
- `kubota_homothety_theorem` (*Satz*, pp. 171–172): if for every generator
  direction `v ≠ 0`, the supporting cylinder cross-sections of `K` and `L` with
  generators parallel to `v` are positively homothetic, then `K` and `L` are
  positively homothetic.
- `cylinderCrossSection_homothetic_of_homothetic`: converse implication showing
  homothetic ovaloids have homothetic cylinder cross-sections in every direction.
- `exists_nontrivial_homothetic_ovaloids`, `exists_nontrivial_hilfssatz_witnesses`:
  non-vacuity and non-collapse witnesses on distinct closed balls of radii `1`
  and `2`.

## Formalization Notes

- Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
- In `IsHomothetic`, homothety is formalized as positive homothety (`0 < r`),
  matching the classical convex-geometry convention of Kubota (1930) where
  parallel supporting planes with the same outer normal correspond under scaling.
- In `hilfssatz_2`, the given plane is parameterized by its nonzero normal `n`
  (`v` parallel to the plane iff `⟪v, n⟫ = 0`), matching the directional
  formulation of *Hilfssatz 2* (p. 172).
- The public domain status of the source article (published in 1930, before the
  1931 US copyright cutoff) is recorded in `formalization.yaml`.
