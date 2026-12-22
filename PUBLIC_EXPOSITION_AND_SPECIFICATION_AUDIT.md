# Exponential Maximum-Degree Lower Bound for 3-Chromatic Uniform Hypergraphs (`JSP-000689` / Erdős Problem #833): Public Mathematical Exposition and Machine-Checked Lean 4 Specification Audit

**Author:** Tyler Wildberger (Independent Researcher, ORCID: `0009-0004-8896-0539`, `https://twildberger.ai`)  
**Mathematical Credit:** Paul Erdős and László Lovász (1975)  
**Target Specification:** Local `Challenge.lean` (incorporating `Finset.IsUniform`, `Finset.HypergraphColorable`, `Finset.HasHypergraphChromaticNumber`, `Finset.hypergraphDegree`, and `Erdos833.erdos_833` verbatim from `google-deepmind/formal-conjectures` @ `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`, plus three local companion theorems)

---

## 1. Mathematical Overview of Erdős Problem #833

A finite hypergraph $H \subseteq \binom{V}{r}$ is **$r$-uniform** if every hyperedge $e \in H$ has $|e| = r$, and is **$k$-colorable** (`H.HypergraphColorable k`, Property B when $k = 2$) if there exists a vertex coloring $c : V \to \{0, \dots, k - 1\}$ under which no hyperedge $e \in H$ is monochromatic. Its chromatic number is **exact chromatic number $3$** (`H.HasHypergraphChromaticNumber 3`) when two conditions both hold:
1. $H$ admits a proper $3$-coloring (`H.HypergraphColorable 3`), and
2. every smaller palette $j < 3$ fails to properly color $H$ (`∀ j < 3, ¬ H.HypergraphColorable j`).

*(Requiring a proper $3$-coloring alongside the failure of every smaller palette $j < 3$ is essential: a non-empty hypergraph with no singleton edges that fails $2$-colorability can have chromatic number strictly larger than $3$, such as the complete $3$-uniform hypergraph $K_7^{(3)}$ on seven vertices, which requires four colors.)*

Erdős asked (no later than 1971; Problem #833 on [erdosproblems.com/833](https://www.erdosproblems.com/833) and `JSP-000689` in The Justin Sun Prize catalog) whether there exists an absolute constant $c > 0$ such that for every $r \ge 2$, every $3$-chromatic $r$-uniform hypergraph $H$ contains a vertex of degree at least $(1 + c)^r$.

In their landmark 1975 Keszthely colloquium paper (*Problems and results on 3-chromatic hypergraphs and some related questions* [ErLo75]), Erdős and Lovász introduced the **Lovász Local Lemma (LLL)** to answer this question in the affirmative (establishing the stronger bound $\Delta(H) > \frac{2^{r-1}}{e r} + \frac{1}{r}$ for non-$2$-colorable $r$-uniform hypergraphs). In this formalization we prove:

1. **Explicit Local Lemma Lower Bound (`Erdos833.erdos_833.variants.erdos_lovasz_explicit`):** Every non-$2$-colorable $r$-uniform hypergraph ($r \ge 2$) on `Fin n` contains a vertex $v$ belonging to at least
   $$\deg_H(v) \ge \frac{2^{r-1}}{4 r}$$
   hyperedges (using the elementary lower bound $(1 - \frac{1}{d+1})^d > \frac{1}{4}$ in place of $e^{-1}$).
2. **All-$r \ge 2$ Exponential Degree Bound (`Erdos833.erdos_833`):** Taking the explicit constant $c = \frac{1}{20} > 0$:
   - For $2 \le r \le 7$, if every vertex had degree $\le 1$, all hyperedges in $H$ would be pairwise vertex-disjoint of size $r \ge 2$ and hence $2$-colorable (`Erdos833.erdos_833.variants.degree_one_two_colorable`); thus $\Delta(H) \ge 2 > (21/20)^7 \ge (1 + c)^r$.
   - For $r \ge 8$, elementary induction shows $(21/20)^r \le \frac{2^{r-1}}{4 r}$ (with base $(21/20)^8 < 2 < 4 = \frac{2^7}{32}$ and step multiplier $\frac{2r}{r+1} \ge \frac{16}{9} > \frac{21}{20}$), so $\Delta(H) \ge \frac{2^{r-1}}{4 r} \ge (1 + c)^r$.

---

## 2. MeasureTheory-Free Proof Architecture in Lean `v4.36.0`

Rather than constructing product probability spaces and measurable conditional-probability sigma-algebras in `MeasureTheory`, we formalize the Symmetric Lovász Local Lemma directly over finite sets of Boolean colorings `Finset (V → Bool)` via exact `Finset.card` inequalities:

### 2.1 Exact $(r - 1)$-Vertex Edge-Resampling Injection (`two_pow_mul_card_badOnEdge_disjoint`)

For any hyperedge family $S \subseteq H$, let $\mathrm{Good}(S) = \{f : V \to \mathrm{Bool} \mid \forall e' \in S,\; e' \text{ is non-monochromatic}\}$ and $\mathrm{Bad}(S, e) = \{f \in \mathrm{Good}(S) \mid e \text{ is monochromatic under } f\}$.

Suppose $e \in H$ ($|e| = r \ge 1$, pick anchor $v_0 \in e$) is vertex-disjoint from every hyperedge $e' \in S_0$. Every $f \in \mathrm{Bad}(S_0, e)$ is constant on $e$ with value $f(v_0) \in \{\mathrm{false}, \mathrm{true}\}$. Define
$$\Phi : \bigl((e \setminus \{v_0\}) \to \mathrm{Bool}\bigr) \times \mathrm{Bad}(S_0, e) \longrightarrow \mathrm{Good}(S_0)$$
by keeping $v_0$ at color $f(v_0)$, overwriting $e \setminus \{v_0\}$ with $h : (e \setminus \{v_0\}) \to \mathrm{Bool}$, and keeping $V \setminus e$ equal to $f|_{V \setminus e}$.
- **Image in $\mathrm{Good}(S_0)$:** Because every $e' \in S_0$ is disjoint from $e$, $\Phi(h, f)|_{e'} = f|_{e'}$ remains non-monochromatic.
- **Injectivity:** Evaluating $\Phi(h, f)$ at $v_0$ recovers the constant value $f(v_0)$ of $f$ across all of $e$; evaluating outside $e$ recovers $f|_{V \setminus e}$; and evaluating on $e \setminus \{v_0\}$ recovers $h$.

Since $|(e \setminus \{v_0\}) \to \mathrm{Bool}| = 2^{r-1}$, `Finset.card_le_card_of_injOn` immediately gives
$$2^{r-1} \, |\mathrm{Bad}(S_0, e)| \le |\mathrm{Good}(S_0)|.$$

### 2.2 Strong-Induction Symmetric Lovász Local Lemma (`symmetric_lll_hypergraph`)

Suppose every $e \in H$ intersects at most $d$ other hyperedges in $H \setminus \{e\}$, and $x \in [0, 1)$ satisfies $1 \le 2^{r-1} x (1 - x)^d$. By strong induction on $m = |S|$ for $S \subseteq H$ and $e \in H \setminus S$, split $S = S_{\mathrm{hit}} \sqcup S_{\mathrm{disj}}$ into hyperedges intersecting $e$ ($|S_{\mathrm{hit}}| \le d$) and hyperedges disjoint from $e$:
1. Monotonicity $\mathrm{Bad}(S, e) \subseteq \mathrm{Bad}(S_{\mathrm{disj}}, e)$ combined with `two_pow_mul_card_badOnEdge_disjoint` yields $2^{r-1} |\mathrm{Bad}(S, e)| \le |\mathrm{Good}(S_{\mathrm{disj}})|$.
2. Telescoping the strong-induction hypothesis $|\mathrm{Good}(\mathrm{insert}\; a\; T)| \ge (1 - x) |\mathrm{Good}(T)|$ across the $\le d$ insertions transforming $S_{\mathrm{disj}}$ into $S$ (`card_good_chain_lower`) yields $|\mathrm{Good}(S)| \ge (1 - x)^{|S_{\mathrm{hit}}|} |\mathrm{Good}(S_{\mathrm{disj}})| \ge (1 - x)^d |\mathrm{Good}(S_{\mathrm{disj}})|$.
3. Chaining these two inequalities with $1 \le 2^{r-1} x (1 - x)^d$ gives $|\mathrm{Bad}(S, e)| \le x |\mathrm{Good}(S)|$, and hence $|\mathrm{Good}(\mathrm{insert}\; e\; S)| = |\mathrm{Good}(S)| - |\mathrm{Bad}(S, e)| \ge (1 - x) |\mathrm{Good}(S)|$.

Applying the global product bound from $\emptyset$ to $H$ yields $|\mathrm{Good}(H)| \ge (1 - x)^{|H|} 2^{|V|} > 0$, producing an explicit proper $2$-coloring!

### 2.3 Elementary Exponential Bound & Projective Fano Non-Vacuity (`fano_nonvacuity_main`)

- For $d \ge 1$, setting $x = \frac{1}{d + 1} \in (0, 1)$ uses $\frac{d+1}{d} = 1 + \frac{1}{d} \le e^{1/d} \implies \bigl(\frac{d+1}{d}\bigr)^d \le e < 4$ (`Real.add_one_le_exp` + `Real.exp_one_lt_d9`), giving $(1 - x)^d > \frac{1}{4}$ (`one_sub_inv_succ_pow_gt_quarter`). In an $r$-uniform hypergraph of max-degree $\Delta \ge 1$, each edge meets at most $d = r(\Delta - 1)$ other edges, with $d + 1 \le r \Delta$; hence $4 r \Delta < 2^{r-1}$ forces $2^{r-1} x (1 - x)^d > 4(d + 1) \cdot \frac{1}{d + 1} \cdot \frac{1}{4} = 1$, contradicting $\neg\mathrm{Colorable}(H, 2)$.
- To certify that `H.IsUniform r` and `H.HasHypergraphChromaticNumber 3` are simultaneously satisfiable without vacuity, `fanoHypergraph` constructs the $7$ cyclic lines $\{i, i+1, i+3\} \pmod 7$ of $PG(2, 2)$ on `Fin 7`:
  - `3`-uniformity and `3`-regularity hold by kernel decision on `Fin 7`;
  - proper `3`-colorability is witnessed by coloring $\{0, 1, 2\} \mapsto 0$, $\{3, 4, 5\} \mapsto 1$, $\{6\} \mapsto 2$;
  - non-`2`-colorability (`fanoHypergraph_not_colorable_two`) is proved with **zero `native_decide`** via projective double counting on $S_0 = c^{-1}(0)$ ($m = |S_0|$): if no Fano line were monochromatic, every line $L$ would satisfy $|L \cap S_0| \in \{1, 2\}$, so $|(L \cap S_0)_{\neq}^2| + 2 = 2 |L \cap S_0|$; summing over all $7$ lines yields $m(m - 1) + 14 = 6m$, i.e. $m^2 - 7m + 14 = 0$ (discriminant $-7 < 0$), impossible!

---

## 3. Specification & Non-Vacuity Audit (`Challenge.lean` vs. `Solution.lean`)

| Specification Check | Mechanism & Scope | Status |
| :--- | :--- | :--- |
| **Local `Challenge.lean` vs. `Solution.lean` Comparison** | `Audit.lean` reads local `Challenge.lean` and local `Solution.lean` at elaboration time and checks segment-for-segment declaration parity across all four theorems (without querying external repositories). | Machine-checked at compile time (`Audit.lean`) and by `comparator.json`. |
| **Upstream `FormalConjectures` Provenance** | `Finset.IsUniform`, `Finset.HypergraphColorable`, `Finset.HasHypergraphChromaticNumber`, and `Finset.hypergraphDegree` (`FormalConjecturesForMathlib/Combinatorics/Hypergraph/Basic.lean`) and `Erdos833.erdos_833` (`FormalConjectures/ErdosProblems/833.lean`) were copied verbatim from `google-deepmind/formal-conjectures` commit `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`; the three `Erdos833.erdos_833.variants.*` theorems are local companion declarations introduced in `Challenge.lean`. | Verified against upstream revision `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`. |
| **Hypothesis Non-Vacuity (`χ = 3`)** | `Erdos833.erdos_833.variants.fano_nonvacuity` constructs a concrete $3$-uniform hypergraph on `Fin 7` satisfying `HasHypergraphChromaticNumber 3` (proper $3$-coloring exists and every palette $j < 3$ fails). | Proved in `Solution.lean` (`PG(2, 2)`, uniform degree $3 \ge (21/20)^3$). |
| **Explicit Lower Bound & Small-Degree Boundary** | `Erdos833.erdos_833.variants.degree_one_two_colorable` proves $\Delta(H) \le 1 \implies \mathrm{HypergraphColorable}\; H\; 2$, while `erdos_lovasz_explicit` establishes the explicit exponential lower bound $\deg_H(v) \ge 2^{r-1}/(4r)$. | Proved for all $r \ge 2$ and $n \ge 0$. |
| **Axiom & Kernel Hygiene** | Compile-time `Audit.lean` (`collectAxioms`) + external `leanchecker --fresh Solution`. | Strictly `[propext, Classical.choice, Quot.sound]`; `0` `sorryAx`, `0` `Lean.ofReduceBool` / `native_decide`. |
