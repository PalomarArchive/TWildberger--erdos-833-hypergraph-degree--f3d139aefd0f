# Erdős Problem #833 (`JSP-000689`): Exponential Maximum-Degree Lower Bound for 3-Chromatic Uniform Hypergraphs — Lean 4.36.0 Formalization

Standalone, zero-`sorry`, zero-`native_decide` **Lean `v4.36.0`** (stock Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Palomar `v0.4`) formalization for **Erdős Problem #833** (`JSP-000689`, *Must a uniform hypergraph requiring three colors have maximum degree exponential in its edge size?* — Erdős & Lovász 1975).

---

## 1. Main Machine-Checked Theorems (`Solution.lean`)

**Provenance relative to `google-deepmind/formal-conjectures` (`7db2ea3b91bfbd0ab620215163e6c488bbb916d5`):**
- The four hypergraph helper definitions (`Finset.IsUniform`, `Finset.HypergraphColorable`, `Finset.HasHypergraphChromaticNumber`, and `Finset.hypergraphDegree`) are copied verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Basic.lean`, and the main theorem statement `Erdos833.erdos_833` is copied verbatim from `FormalConjectures/ErdosProblems/833.lean` (at upstream commit `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`).
- The three `Erdos833.erdos_833.variants.*` theorems are package-specific companion theorems defined locally in `Challenge.lean` and proved in `Solution.lean`.
- `Audit.lean` performs a local compile-time comparison between `Challenge.lean` and `Solution.lean` (and checks `#print axioms`); it does not query the external `formal-conjectures` repository.

| Theorem in `Solution.lean` | Origin | Mathematical Result Established | Status & Axiom Footprint |
| :--- | :--- | :--- | :--- |
| `Erdos833.erdos_833` | Verbatim from `FormalConjectures/ErdosProblems/833.lean` (`7db2ea3b`) | **Erdős Problem #833 (Erdős–Lovász 1975):** $\exists c > 0,\; \forall r \ge 2,\; \forall H \subseteq \binom{[n]}{r},\; \chi(H) = 3 \implies \exists v,\; (1 + c)^r \le \deg_H(v)$ (where $\chi(H) = 3$ requires a proper $3$-coloring and rules out every palette $j < 3$; witnessed explicitly at $c = 1/20$). | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `Erdos833.erdos_833.variants.erdos_lovasz_explicit` | Local companion in `Challenge.lean` | **Explicit Local Lemma Lower Bound ($2^{r-1}/(4r)$):** $\forall r \ge 2,\; \forall H \subseteq \binom{[n]}{r},\; \neg\text{Colorable}(H, 2) \implies \exists v,\; \frac{2^{r-1}}{4r} \le \deg_H(v)$ (an elementary corollary of the stronger bound $> \frac{2^{r-1}}{e r} + \frac{1}{r}$ proved by Erdős & Lovász 1975). | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `Erdos833.erdos_833.variants.fano_nonvacuity` | Local companion in `Challenge.lean` | **Fano Plane Non-Vacuity Witness ($PG(2, 2)$, $r = 3$):** Explicit $7$-point, $7$-line $3$-uniform hypergraph on `Fin 7` satisfying `HasHypergraphChromaticNumber 3` with $\deg_H(v) = 3$ for all $v$. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `Erdos833.erdos_833.variants.degree_one_two_colorable` | Local companion in `Challenge.lean` | **Small-Degree Two-Colorability Boundary ($\Delta(H) \le 1 \implies 2$-colorable):** Every $r$-uniform hypergraph ($r \ge 2$) of maximum vertex degree $\le 1$ is $2$-colorable. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |

---

## 2. Package Architecture

- `Challenge.lean`: Frozen local specification containing the four hypergraph definitions from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Basic.lean` (`7db2ea3b91bfbd0ab620215163e6c488bbb916d5`), the verbatim main statement `Erdos833.erdos_833` from `FormalConjectures/ErdosProblems/833.lean`, and the three local companion theorems (`erdos_lovasz_explicit` proving $\ge 2^{r-1}/(4r)$, `fano_nonvacuity`, and `degree_one_two_colorable`).
- `Erdos833Proofs.lean`: Self-contained, `MeasureTheory`-free finite-combinatorial Symmetric Lovász Local Lemma (`symmetric_lll_hypergraph`) over uniform Boolean colorings `V → Bool` via an exact $(r-1)$-vertex edge-resampling injection (`two_pow_mul_card_badOnEdge_disjoint`), elementary convexity bound $(1 - \frac{1}{d+1})^d \ge e^{-1} > \frac{1}{4}$ (`one_sub_inv_succ_pow_gt_quarter`), regime synthesis for $2 \le r \le 7$ and $r \ge 8$, and projective first/second-moment non-2-colorability proof for the Fano plane $PG(2, 2)$.
- `Solution.lean`: Discharges all four `Challenge.lean` theorems with zero `Challenge` import.
- `Audit.lean`: Local compile-time metaprogram verifying standard axioms (`⊆ [propext, Classical.choice, Quot.sound]`) and byte-exact declaration-skeleton parity between local `Challenge.lean` and local `Solution.lean`.
- `PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md`: Self-contained mathematical exposition and specification audit.
- `comparator.json` & `formalization.yaml`: Palomar `v0.4` comparator manifest and metadata.

---

## 3. Build & Independent Kernel Verification

```bash
LEAN_NUM_THREADS=2 lake build Challenge Solution Audit
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```
