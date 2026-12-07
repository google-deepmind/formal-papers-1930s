# Gruppentheoretischer Beweis des Äquivalenz- und Enthaltenseinsatzes in der Theorie der Matrizen mit ganzen Koeffizienten

> This formalization is of the published version of the paper (DOI `10.2183/pjab1912.6.217`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kenjiro Shoda, *Gruppentheoretischer Beweis des Äquivalenz- und Enthaltenseinsatzes in der Theorie der Matrizen mit ganzen Koeffizienten*, *Proceedings of the Imperial Academy* **6**, No. 5 (1930), pp. 217–219 (`doi:10.2183/pjab1912.6.217`; public domain in the United States).

## Main Results

- `smith_normal_form_canonical` (`Part1.lean`, p. 218): Every `m × n` integer matrix is unimodularly equivalent over `ℤ` to its canonical diagonal Smith Normal Form `diagRect m n (invariantFactor A)`.
- `frobenius_equivalence_theorem` (`Part1.lean`, pp. 217–218): Two `m × n` integer matrices are mutually contained (`MatrixEquiv`) iff they have the same invariant factors (elementary divisors).
- `frobenius_unimodular_equiv_iff_equiv` (`Part1.lean`, p. 218): Mutual containment equivalence over `ℤ` coincides with unimodular equivalence (`MatrixUnimodularEquiv`).
- `frobenius_equiv_iff_detDivisor` (`Part1.lean`, pp. 217–218): Equivalence over `ℤ` in terms of determinantal divisors `detDivisor A k`.
- `frobenius_containment_theorem` (`Main.lean`, pp. 218–219): Shoda's group-theoretic proof via `RightGroup` and `LeftGroup` that `A` is contained in `B` (`∃ P Q, P * A * Q = B`) iff `intMatrixRank B ≤ intMatrixRank A` and `invariantFactor A k ∣ invariantFactor B k` for all `k < intMatrixRank B`.
- `frobenius_relative_containment_theorem` (`Main.lean`, p. 219): Relative containment modulo `d` (`P * A * Q ≡ B (mod d)`) holds iff `Nat.gcd (invariantFactor A k) d ∣ Nat.gcd (invariantFactor B k) d` for all `k`, proved via the finite abelian groups `RightGroupMod` and `LeftGroupMod`.
- `frobenius_relative_equivalence_theorem` (`Main.lean`, p. 219): Relative equivalence modulo `d` holds iff `Nat.gcd (invariantFactor A k) d = Nat.gcd (invariantFactor B k) d` for all `k`.

## Formalization Notes

- **Original language & terminology:** The source paper is in German. Following Frobenius (1879) and Shoda (1930), *"Elementarteiler"* refers to the invariant factors `invariantFactor A k = d_{k+1}(A) / d_k(A)` (diagonal entries of the Smith Normal Form, where `d_k(A)` is the gcd of all `k × k` minors).
- **Dimension, indexing, and modulus conventions:** Shoda writes an `n × m` matrix (`n` rows, `m` columns) and 1-indexed invariant factors `λ = 1, 2, …`; the formalization uses `m × n` matrices (`Matrix (Fin m) (Fin n) ℤ`) and 0-indexed `invariantFactor A k` (`k : ℕ`), so `m ≤ n` in `Part1.lean`/`Main.lean` corresponds to `n ≥ m` in Shoda (pp. 218–219), and `RightGroup`/`LeftGroup` correspond to `𝔄`/`𝔄'` up to this `(m, n)` swap. Relative containment/equivalence modulo an integer takes `d : ℕ`, which covers all integer moduli because congruence modulo `-d` coincides with congruence modulo `d` (and `d = 0` recovers exact containment/equivalence over `ℤ`).
- **Source statement clarification (pp. 217–218):** On p. 217 Shoda defines *"`A` ist unter `B` enthalten"* by `P * A * Q = B`, whereas in stating the Containment Theorem on p. 218 (*"Eine Matrix `B` ist dann und nur dann unter einer anderen `A` enthalten..."*) and the minor-gcd divisibility on pp. 217–218 he swaps the letters `A` and `B` relative to his definition (p. 217) and proof (`P * A * Q = B`, p. 219). The formalization keeps `MatrixContained A B` (`∃ P Q, P * A * Q = B`) consistent throughout, yielding `intMatrixRank B ≤ intMatrixRank A` and `invariantFactor A k ∣ invariantFactor B k`.
- **Axioms:** Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.

