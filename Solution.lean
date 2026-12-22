/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Asymptotics.Defs
import Erdos833Proofs

/-!
# Erdős Problem 833 (`JSP-000689`): Exponential Maximum-Degree Lower Bound for 3-Chromatic Uniform Hypergraphs (`Solution.lean`)

Discharges every theorem in `Challenge.lean` (`Erdos833.erdos_833`,
`Erdos833.erdos_833.variants.erdos_lovasz_explicit`, `Erdos833.erdos_833.variants.fano_nonvacuity`,
and `Erdos833.erdos_833.variants.degree_one_two_colorable`) unconditionally in Lean `v4.36.0` over
stock Mathlib with verbatim public definitions (`Finset.IsUniform`, `Finset.HypergraphColorable`,
`Finset.HasHypergraphChromaticNumber`, and `Finset.hypergraphDegree`) and zero `Challenge` import.
-/

@[expose] public section

namespace Finset

/-- `H.IsUniform r` means that every hyperedge `e ∈ H` has cardinality `r` (copied verbatim from
`FormalConjecturesForMathlib/Combinatorics/Hypergraph/Basic.lean` in
`google-deepmind/formal-conjectures` @ `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`). -/
def IsUniform {V : Type*} (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.card = r

/-- `H.HypergraphColorable k` means that `V` admits a `k`-coloring with no monochromatic hyperedge
in `H` (copied verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Basic.lean` in
`google-deepmind/formal-conjectures` @ `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`). -/
def HypergraphColorable {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- `H.HasHypergraphChromaticNumber k` means that `H` is `k`-colorable and not `j`-colorable for any
`j < k` (copied verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Basic.lean` in
`google-deepmind/formal-conjectures` @ `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`). -/
def HasHypergraphChromaticNumber {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

/-- `H.hypergraphDegree v` is the number of hyperedges `e ∈ H` containing vertex `v` (copied
verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Basic.lean` in
`google-deepmind/formal-conjectures` @ `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`). -/
def hypergraphDegree {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (v : V) : ℕ :=
  #{e ∈ H | v ∈ e}

end Finset

namespace Erdos833

open Filter Asymptotics

/-- Does there exist an absolute constant $c>0$ such that, for all $r\geq 2$, in any $r$-uniform
hypergraph with chromatic number $3$ there is a vertex contained in at least $(1+c)^r$ many edges?
This was solved by Erdős and Lovász [ErLo75], who proved in particular that there is a vertex
contained in at least $\frac{2^{r-1}}{4r}$ many edges. -/
theorem erdos_833 :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        H.IsUniform r →
        H.HasHypergraphChromaticNumber 3 →
        ∃ v : Fin n, (1 + c) ^ r ≤ (H.hypergraphDegree v : ℝ) := by
  exact Erdos833Proofs.erdos_833_main

/-- **Explicit Local Lemma Degree Lower Bound (`2^(r - 1) / (4 * r)`):**
For every $r \ge 2$ and every $r$-uniform hypergraph $H$ on `Fin n` that is not $2$-colorable (in
particular, whenever $H$ has chromatic number $3$), this theorem establishes that some vertex $v$
belongs to at least $\frac{2^{r-1}}{4 r}$ hyperedges. (In [ErLo75], Erdős and Lovász proved the
stronger inequality $> \frac{2^{r-1}}{e r} + \frac{1}{r}$.) -/
theorem erdos_833.variants.erdos_lovasz_explicit :
    ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        H.IsUniform r →
        ¬ H.HypergraphColorable 2 →
        ∃ v : Fin n, (2 : ℝ) ^ (r - 1) / (4 * (r : ℝ)) ≤ (H.hypergraphDegree v : ℝ) := by
  exact Erdos833Proofs.erdos_lovasz_explicit_main

/-- **Non-Vacuity Witness (The 7-Point, 7-Line $3$-Uniform Fano Plane $PG(2, 2)$):**
There exists a $3$-uniform hypergraph on `Fin 7` with exact chromatic number $3$ in which every
vertex has degree $3$. -/
theorem erdos_833.variants.fano_nonvacuity :
    ∃ H : Finset (Finset (Fin 7)),
      H.IsUniform 3 ∧
      H.HasHypergraphChromaticNumber 3 ∧
      ∀ v : Fin 7, H.hypergraphDegree v = 3 := by
  exact Erdos833Proofs.fano_nonvacuity_main

/-- **Small-Degree Two-Colorability Boundary ($\Delta(H) \le 1$ implies $2$-colorability for $r \ge 2$):**
Every $r$-uniform hypergraph ($r \ge 2$) of maximum vertex degree at most $1$ consists of pairwise
vertex-disjoint hyperedges of size $\ge 2$ and is therefore $2$-colorable (so its chromatic number
cannot be $3$). -/
theorem erdos_833.variants.degree_one_two_colorable :
    ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        H.IsUniform r →
        (∀ v : Fin n, H.hypergraphDegree v ≤ 1) →
        H.HypergraphColorable 2 := by
  exact Erdos833Proofs.degree_one_two_colorable_main

end Erdos833
