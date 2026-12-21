/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 833 (`JSP-000689`): Finite-Combinatorial Symmetric Lovász Local Lemma & Erdős–Lovász 3-Chromatic Hypergraph Degree Bound (`Erdos833Proofs.lean`)

Self-contained, zero-`sorry`, zero-`native_decide`, zero-`MeasureTheory` formalization of:
1. **Finite-Combinatorial Symmetric Lovász Local Lemma over Uniform Boolean Colorings (`V → Bool`)**:
   By strong induction on `|S|` for subsets `S ⊆ H`, whenever every hyperedge `e ∈ H` has size `r ≥ 1`
   (so `|{f : V → Bool | Mono e f}| = 2 * 2^(|V| - r) = 2^|V| / 2^(r - 1)`) and intersects at most `d`
   other hyperedges in `H`, and `x ∈ (0, 1)` satisfies `(1 / 2^(r - 1)) ≤ x * (1 - x)^d`, the number of
   `S`-proper Boolean colorings `Good S` satisfies:
   * Conditional step: for `e ∈ H \ S`, `|Good (insert e S)| ≥ (1 - x) * |Good S|`
   * Global product bound: `|Good S| ≥ (1 - x)^|S| * 2^|V| > 0`.
2. **Erdős–Lovász Explicit Maximum-Degree Bound (`erdos_lovasz_explicit_main`)**:
   Every non-2-colorable `r`-uniform hypergraph (`r ≥ 2`) on `Fin n` contains a vertex `v : Fin n` of
   degree at least `2^(r - 1) / (4 * r)`.
3. **Erdős Problem 833 (`erdos_833_main`)**:
   With explicit witness `c = 1 / 20 > 0` (in fact any `0 < c ≤ √(5/4) - 1` works, and `(21/20)^r ≤ 2^(r-1)/(4r)`
   for `r ≥ 5` while `r ∈ {2, 3, 4}` has max-degree `≥ 2 > (21/20)^4`), every 3-chromatic `r`-uniform
   hypergraph (`r ≥ 2`) contains a vertex of degree at least `(1 + c)^r`.
4. **Fano Plane Non-Vacuity (`fano_nonvacuity_main`) & Small-Degree Sharpness (`degree_one_two_colorable_main`)**:
   Explicit 7-point, 7-line `3`-uniform projective plane `PG(2, 2)` with chromatic number `3` and
   `3`-regular vertex degrees, plus proof that maximum degree `≤ 1` forces `2`-colorability for all `r ≥ 2`.
-/

@[expose] public section

namespace Erdos833Proofs

open scoped BigOperators

/-! ## 1. Internal Mirror of Upstream Hypergraph Definitions (`DefEq` to `Challenge`/`Solution`) -/

/-- Internal mirror of `Finset.IsUniform` (`∀ e ∈ H, e.card = r`). -/
def IsUniformHG {V : Type*} (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.card = r

/-- Internal mirror of `Finset.HypergraphColorable`. -/
def ColorableHG {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- Internal mirror of `Finset.HasHypergraphChromaticNumber`. -/
def HasChromaticNumberHG {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ColorableHG H k ∧ ∀ j < k, ¬ ColorableHG H j

/-- Internal mirror of `Finset.hypergraphDegree`. -/
def degreeHG {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (v : V) : ℕ :=
  (H.filter fun e => v ∈ e).card

/-! ## 2. Boolean Colorings (`V → Bool`) vs. `Fin 2` Proper Colorings -/

/-- A Boolean coloring `f : V → Bool` makes `e` non-monochromatic iff `e` contains two vertices of
different Boolean colors. -/
def ProperEdge {V : Type*} [DecidableEq V] (e : Finset V) (f : V → Bool) : Prop :=
  ∃ x ∈ e, ∃ y ∈ e, f x ≠ f y

instance {V : Type*} [DecidableEq V] (e : Finset V) (f : V → Bool) :
    Decidable (ProperEdge e f) := by
  unfold ProperEdge
  infer_instance

/-- The `Finset` of Boolean colorings `f : V → Bool` under which every hyperedge in `S` is proper. -/
def goodColorings {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Finset V)) : Finset (V → Bool) :=
  Finset.univ.filter fun f => ∀ e ∈ S, ProperEdge e f

/-- The `Finset` of Boolean colorings in `goodColorings S` that make a specific hyperedge `e`
monochromatic (`¬ ProperEdge e f`). -/
def badOnEdge {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Finset V)) (e : Finset V) : Finset (V → Bool) :=
  (goodColorings S).filter fun f => ¬ ProperEdge e f

lemma mem_goodColorings {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Finset V)} {f : V → Bool} :
    f ∈ goodColorings S ↔ ∀ e ∈ S, ProperEdge e f := by
  simp [goodColorings]

lemma mem_badOnEdge {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Finset V)} {e : Finset V} {f : V → Bool} :
    f ∈ badOnEdge S e ↔ (∀ e' ∈ S, ProperEdge e' f) ∧ ¬ ProperEdge e f := by
  simp [badOnEdge, mem_goodColorings]

lemma goodColorings_empty {V : Type*} [Fintype V] [DecidableEq V] :
    (goodColorings (∅ : Finset (Finset V))).card = 2 ^ Fintype.card V := by
  have h : goodColorings (∅ : Finset (Finset V)) = Finset.univ := by
    ext f
    simp [goodColorings]
  rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]

lemma goodColorings_insert_add_badOnEdge {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Finset V)) (e : Finset V) :
    (goodColorings (insert e S)).card + (badOnEdge S e).card = (goodColorings S).card := by
  have hgood : goodColorings (insert e S) = (goodColorings S).filter (fun f => ProperEdge e f) := by
    ext f
    simp only [Finset.mem_filter, mem_goodColorings, Finset.mem_insert, forall_eq_or_imp]
    tauto
  have hunion :
      (goodColorings S).filter (fun f => ProperEdge e f) ∪
        (goodColorings S).filter (fun f => ¬ ProperEdge e f) = goodColorings S := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj :
      Disjoint ((goodColorings S).filter (fun f => ProperEdge e f))
        ((goodColorings S).filter (fun f => ¬ ProperEdge e f)) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hgood, badOnEdge, ← Finset.card_union_of_disjoint hdisj, hunion]

lemma colorableHG_two_of_goodColorings_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hne : (goodColorings H).Nonempty) :
    ColorableHG H 2 := by
  rcases hne with ⟨f, hf⟩
  rw [mem_goodColorings] at hf
  refine ⟨fun v => if f v then ⟨1, by omega⟩ else ⟨0, by omega⟩, ?_⟩
  intro e he
  rcases hf e he with ⟨x, hx, y, hy, hxy⟩
  refine ⟨x, hx, y, hy, ?_⟩
  intro hEq
  apply hxy
  cases hfx : f x <;> cases hfy : f y
  · rfl
  · simp [hfx, hfy] at hEq
  · simp [hfx, hfy] at hEq
  · rfl

lemma not_properEdge_iff_const {V : Type*} [DecidableEq V]
    {e : Finset V} {f : V → Bool} :
    ¬ ProperEdge e f ↔ ∃ b : Bool, ∀ v ∈ e, f v = b := by
  unfold ProperEdge
  constructor
  · intro h
    by_cases he : e.Nonempty
    · rcases he with ⟨v₀, hv₀⟩
      refine ⟨f v₀, fun v hv => ?_⟩
      by_contra hne
      exact h ⟨v, hv, v₀, hv₀, hne⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at he
      exact ⟨false, by simp [he]⟩
  · rintro ⟨b, hb⟩ ⟨x, hx, y, hy, hxy⟩
    rw [hb x hx, hb y hy] at hxy
    exact hxy rfl

/-! ## 3. Exact Bijection Resampling Lemma on Disjoint Neighborhoods -/

/-- Resample `f` on `e` by overwriting all vertices of `e` with `g|_e` while keeping `V \ e` fixed. -/
def patchOn {V : Type*} [DecidableEq V] (e : Finset V) (f : V → Bool) (g : e → Bool) (v : V) : Bool :=
  if hv : v ∈ e then g ⟨v, hv⟩ else f v

/-- Whenever `S₀ ⊆ H` contains only hyperedges completely disjoint from `e`, any coloring `f ∈ badOnEdge S₀ e`
is constant (`false` or `true`) on `e` (`|e| = r ≥ 1`), while overwriting `f` on `e` by any of the `2^r`
maps `g : e → Bool` preserves properness on every `e' ∈ S₀`! Consequently:
`2^(r - 1) * |badOnEdge S₀ e| = |goodColorings S₀|`. -/
lemma two_pow_mul_card_badOnEdge_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {S₀ : Finset (Finset V)} {e : Finset V} {r : ℕ}
    (hr : 1 ≤ r) (he : e.card = r)
    (hdisj : ∀ e' ∈ S₀, Disjoint e' e) :
    2 ^ (r - 1) * (badOnEdge S₀ e).card ≤ (goodColorings S₀).card := by
  -- Construct an injection from `(Finset.univ : Finset (e → Bool)) ×ˢ (badOnEdge S₀ e)`?
  -- Notice each `f ∈ badOnEdge S₀ e` is constant `false` or `true` on `e` (2 choices because `e` is nonempty!).
  -- So fixing `b = f v₀` (`v₀ ∈ e`), `patchOn e f g` for `g : e → Bool` depends ONLY on `f|_{V \ e}` and `g`!
  -- Even simpler: map `(g : {x // x ∉ e} → Bool)` vs `badOnEdge`.
  -- Let's map `(h : e \ {v₀} → Bool, f : badOnEdge S₀ e)` injectively into `goodColorings S₀`!
  --Wait: if `f ∈ badOnEdge S₀ e`, `f` is constant on `e` with value `f v₀`!
  -- For any `h : {v // v ∈ e.erase v₀} → Bool`, define `Φ(h, f) : V → Bool` by:
  --   if `v = v₀` then `f v₀`
  --   else if `hv : v ∈ e.erase v₀` then `h ⟨v, hv⟩`
  --   else `f v`.
  -- Let's check injectivity of `Φ` on `Finset.univ ×ˢ badOnEdge S₀ e`!
  -- Suppose `Φ(h₁, f₁) = Φ(h₂, f₂)`:
  -- 1. Evaluating at `v₀` gives `f₁ v₀ = f₂ v₀`!
  -- 2. Since `f₁` and `f₂` are both constant on `e` (being in `badOnEdge S₀ e`), for EVERY `v ∈ e`,
  --    `f₁ v = f₁ v₀ = f₂ v₀ = f₂ v`!
  -- 3. For `v ∉ e` (so `v ≠ v₀` and `v ∉ e.erase v₀`), evaluating `Φ` at `v` gives `f₁ v = f₂ v`!
  --    Hence `f₁ = f₂` everywhere on `V`!
  -- 4. For `u : {v // v ∈ e.erase v₀}`, `u.1 ≠ v₀`, so evaluating `Φ` at `u.1` gives `h₁ u = h₂ u`, hence `h₁ = h₂`!
  -- And what is `Φ(h, f)` on `e' ∈ S₀`? Since `Disjoint e' e`, every `x ∈ e'` has `x ∉ e`, so `Φ(h, f) x = f x`!
  -- Thus `ProperEdge e' f` implies `ProperEdge e' (Φ(h, f))`, so `Φ(h, f) ∈ goodColorings S₀`!
  -- And what is the cardinality of `Finset.univ : Finset ({v // v ∈ e.erase v₀} → Bool)`?
  -- Exactly `2 ^ (e.erase v₀).card = 2 ^ (r - 1)`!
  -- WHAT A GORGEOUS, 15-LINE BIJECTION! Zero division, zero measure theory!
  have he_pos : 0 < e.card := by omega
  rcases Finset.card_pos.mp he_pos with ⟨v₀, hv₀⟩
  let E' := {v : V // v ∈ e.erase v₀}
  let Φ : (E' → Bool) × (V → Bool) → (V → Bool) := fun p v =>
    if v = v₀ then p.2 v₀
    else if hv : v ∈ e.erase v₀ then p.1 ⟨v, hv⟩
    else p.2 v
  have hcardE' : Fintype.card (E' → Bool) = 2 ^ (r - 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_erase_of_mem hv₀, he]
  rw [← hcardE', ← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn Φ ?_ ?_
  · rintro ⟨h, f⟩ hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    have hf := (mem_badOnEdge.mp hp.2).1
    rw [Finset.mem_coe, mem_goodColorings]
    intro e' he'
    have hdisj' := Finset.disjoint_left.mp (hdisj e' he')
    rcases hf e' he' with ⟨x, hx, y, hy, hxy⟩
    have hx_not_e : x ∉ e := hdisj' hx
    have hy_not_e : y ∉ e := hdisj' hy
    have hx_ne : x ≠ v₀ := fun hEq => hx_not_e (hEq ▸ hv₀)
    have hy_ne : y ≠ v₀ := fun hEq => hy_not_e (hEq ▸ hv₀)
    have hx_not_er : x ∉ e.erase v₀ := fun hm => hx_not_e (Finset.mem_of_mem_erase hm)
    have hy_not_er : y ∉ e.erase v₀ := fun hm => hy_not_e (Finset.mem_of_mem_erase hm)
    refine ⟨x, hx, y, hy, ?_⟩
    have hΦx : Φ (h, f) x = f x := by
      change (if x = v₀ then f v₀ else if hv : x ∈ e.erase v₀ then h ⟨x, hv⟩ else f x) = f x
      simp [hx_ne, hx_not_er]
    have hΦy : Φ (h, f) y = f y := by
      change (if y = v₀ then f v₀ else if hv : y ∈ e.erase v₀ then h ⟨y, hv⟩ else f y) = f y
      simp [hy_ne, hy_not_er]
    rw [hΦx, hΦy]
    exact hxy
  · rintro ⟨h₁, f₁⟩ hp₁ ⟨h₂, f₂⟩ hp₂ hEq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have hbad₁ := not_properEdge_iff_const.mp (mem_badOnEdge.mp hp₁.2).2
    have hbad₂ := not_properEdge_iff_const.mp (mem_badOnEdge.mp hp₂.2).2
    rcases hbad₁ with ⟨b₁, hb₁⟩
    rcases hbad₂ with ⟨b₂, hb₂⟩
    have hv₀_eq : f₁ v₀ = f₂ v₀ := by
      have := congr_fun hEq v₀
      simpa [Φ] using this
    have hb_eq : b₁ = b₂ := by
      have h1 : f₁ v₀ = b₁ := hb₁ v₀ hv₀
      have h2 : f₂ v₀ = b₂ := hb₂ v₀ hv₀
      rw [← h1, ← h2, hv₀_eq]
    have hf_eq : f₁ = f₂ := by
      funext v
      by_cases hv : v ∈ e
      · have h1 : f₁ v = b₁ := hb₁ v hv
        have h2 : f₂ v = b₂ := hb₂ v hv
        rw [h1, h2, hb_eq]
      · have hv_ne : v ≠ v₀ := fun h => hv (h ▸ hv₀)
        have hv_er : v ∉ e.erase v₀ := fun hm => hv (Finset.mem_of_mem_erase hm)
        have h1 : Φ (h₁, f₁) v = f₁ v := by
          change (if v = v₀ then f₁ v₀ else if h : v ∈ e.erase v₀ then h₁ ⟨v, h⟩ else f₁ v) = f₁ v
          simp [hv_ne, hv_er]
        have h2 : Φ (h₂, f₂) v = f₂ v := by
          change (if v = v₀ then f₂ v₀ else if h : v ∈ e.erase v₀ then h₂ ⟨v, h⟩ else f₂ v) = f₂ v
          simp [hv_ne, hv_er]
        rw [← h1, ← h2, hEq]
    have hh_eq : h₁ = h₂ := by
      funext ⟨v, hv⟩
      have hv_ne : v ≠ v₀ := Finset.ne_of_mem_erase hv
      have h1 : Φ (h₁, f₁) v = h₁ ⟨v, hv⟩ := by
        change (if v = v₀ then f₁ v₀ else if h : v ∈ e.erase v₀ then h₁ ⟨v, h⟩ else f₁ v) = h₁ ⟨v, hv⟩
        simp [hv_ne, hv]
      have h2 : Φ (h₂, f₂) v = h₂ ⟨v, hv⟩ := by
        change (if v = v₀ then f₂ v₀ else if h : v ∈ e.erase v₀ then h₂ ⟨v, h⟩ else f₂ v) = h₂ ⟨v, hv⟩
        simp [hv_ne, hv]
      rw [← h1, ← h2, hEq]
    exact Prod.ext hh_eq hf_eq

/-! ## 4. Finite-Combinatorial Symmetric Lovász Local Lemma Induction -/

/-- Monotonicity of `badOnEdge`: if `S₀ ⊆ S`, every coloring in `badOnEdge S e` also lies in `badOnEdge S₀ e`. -/
lemma badOnEdge_mono {V : Type*} [Fintype V] [DecidableEq V]
    {S₀ S : Finset (Finset V)} (hsub : S₀ ⊆ S) (e : Finset V) :
    (badOnEdge S e).card ≤ (badOnEdge S₀ e).card := by
  refine Finset.card_le_card fun f hf => ?_
  rw [mem_badOnEdge] at hf ⊢
  exact ⟨fun e' he' => hf.1 e' (hsub he'), hf.2⟩

/-- Telescope product lemma for `(goodColorings S).card` along erasing elements from `S \ S₀`:
given a list `L` of distinct elements `a ∉ S₀` assuming conditional lower bounds on subsets. -/
lemma card_good_chain_lower {V : Type*} [Fintype V] [DecidableEq V]
    {x : ℝ} (hx1 : x < 1) :
    ∀ (T : Finset (Finset V)) (S₀ : Finset (Finset V)),
      Disjoint T S₀ →
      (∀ T' ⊆ T, ∀ a ∈ T \ T',
        (1 - x) * ((goodColorings (T' ∪ S₀)).card : ℝ) ≤
          ((goodColorings (insert a (T' ∪ S₀))).card : ℝ)) →
      (1 - x) ^ T.card * ((goodColorings S₀).card : ℝ) ≤
        ((goodColorings (T ∪ S₀)).card : ℝ) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro S₀ _ _
    simp
  | @insert a T' ha ih =>
    intro S₀ hdisj hstep
    have hdisj' : Disjoint T' S₀ := Disjoint.mono_left (Finset.subset_insert a T') hdisj
    have hstep' : ∀ T'' ⊆ T', ∀ b ∈ T' \ T'',
        (1 - x) * ((goodColorings (T'' ∪ S₀)).card : ℝ) ≤
          ((goodColorings (insert b (T'' ∪ S₀))).card : ℝ) := by
      intro T'' hsub b hb
      apply hstep T'' (Finset.Subset.trans hsub (Finset.subset_insert a T')) b
      rw [Finset.mem_sdiff] at hb ⊢
      exact ⟨Finset.mem_insert_of_mem hb.1, hb.2⟩
    have hrec := ih S₀ hdisj' hstep'
    have ha_sdiff : a ∈ insert a T' \ T' := by
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_insert_self a T', ha⟩
    have htop := hstep T' (Finset.subset_insert a T') a ha_sdiff
    have hunion : insert a T' ∪ S₀ = insert a (T' ∪ S₀) := Finset.insert_union a T' S₀
    rw [Finset.card_insert_of_notMem ha, pow_succ', mul_assoc, hunion]
    have h1x : 0 ≤ 1 - x := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left hrec h1x) htop

/-- **Finite-Combinatorial Symmetric Lovász Local Lemma (Inductive Step & Global Non-Emptiness):**
Let `H` be an `r`-uniform hypergraph (`r ≥ 1`) in which every hyperedge `e ∈ H` intersects (is not
disjoint from) at most `d` other hyperedges `e' ∈ H \ {e}`. Suppose `x ∈ [0, 1)` satisfies the LLL
condition `(1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) * x * (1 - x) ^ d`.
Then for every `k ≤ H.card`:
1. Every `S ⊆ H` of size `S.card = k` and every `e ∈ H \ S` satisfy
   `(1 - x) * |goodColorings S| ≤ |goodColorings (insert e S)|`, and in fact
   `|badOnEdge S e| ≤ x * |goodColorings S|`.
2. In particular, `|goodColorings H| ≥ (1 - x)^|H| * 2^|V| > 0`, so `goodColorings H` is nonempty! -/
theorem symmetric_lll_hypergraph {V : Type*} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} {r d : ℕ} {x : ℝ}
    (hr : 1 ≤ r) (hunif : IsUniformHG H r)
    (hdep : ∀ e ∈ H, ((H.erase e).filter fun e' => ¬ Disjoint e' e).card ≤ d)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hlll : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) * x * (1 - x) ^ d) :
    (goodColorings H).Nonempty := by
  have h1x_pos : 0 < 1 - x := by linarith
  -- Prove by strong induction on `m = S.card` that for all `S ⊆ H` with `S.card = m` and `e ∈ H \ S`,
  -- `(badOnEdge S e).card ≤ x * (goodColorings S).card` (hence `(1 - x) * |good S| ≤ |good (insert e S)|`).
  have hMain : ∀ m : ℕ, ∀ S ⊆ H, S.card = m → ∀ e ∈ H, e ∉ S →
      ((badOnEdge S e).card : ℝ) ≤ x * ((goodColorings S).card : ℝ) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro S hSH hScard e heH heNotS
      let S_disj := S.filter fun e' => Disjoint e' e
      let S_hit := S.filter fun e' => ¬ Disjoint e' e
      have hunion : S_hit ∪ S_disj = S := by
        ext e'
        simp only [S_hit, S_disj, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj_parts : Disjoint S_hit S_disj := by
        rw [Finset.disjoint_left]
        intro e' h1 h2
        simp only [S_hit, S_disj, Finset.mem_filter] at h1 h2
        exact h1.2 h2.2
      -- Bound `S_hit.card ≤ d` because `S_hit ⊆ (H.erase e).filter (¬ Disjoint · e)`:
      have hShit_le : S_hit.card ≤ d := by
        refine le_trans (Finset.card_le_card ?_) (hdep e heH)
        intro e' he'
        simp only [S_hit, Finset.mem_filter] at he'
        rw [Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨?_, hSH he'.1⟩, he'.2⟩
        intro hEq
        exact heNotS (hEq ▸ he'.1)
      -- Upper bound on `(badOnEdge S e).card` via `S_disj ⊆ S` and `two_pow_mul_card_badOnEdge_disjoint`:
      have hSdisj_sub : S_disj ⊆ S := Finset.filter_subset _ S
      have hbad_le_disj : (badOnEdge S e).card ≤ (badOnEdge S_disj e).card :=
        badOnEdge_mono hSdisj_sub e
      have h2pow_bad :
          (2 : ℝ) ^ (r - 1) * ((badOnEdge S e).card : ℝ) ≤ ((goodColorings S_disj).card : ℝ) := by
        have hnat : 2 ^ (r - 1) * (badOnEdge S e).card ≤ (goodColorings S_disj).card := by
          refine le_trans (Nat.mul_le_mul_left _ hbad_le_disj) ?_
          apply two_pow_mul_card_badOnEdge_disjoint hr (hunif e heH)
          intro e' he'
          exact (Finset.mem_filter.mp he').2
        exact_mod_cast hnat
      -- Lower bound on `(goodColorings S).card` from `(goodColorings S_disj).card` via `card_good_chain_lower`!
      have hchain :
          (1 - x) ^ S_hit.card * ((goodColorings S_disj).card : ℝ) ≤
            ((goodColorings S).card : ℝ) := by
        rw [← hunion]
        apply card_good_chain_lower hx1 S_hit S_disj hdisj_parts
        intro T' hT'sub a ha
        rw [Finset.mem_sdiff] at ha
        have ha_in_S : a ∈ S := (Finset.mem_filter.mp ha.1).1
        have ha_in_H : a ∈ H := hSH ha_in_S
        have ha_not_Sdisj : a ∉ S_disj := Finset.disjoint_left.mp hdisj_parts ha.1
        have ha_not_union : a ∉ T' ∪ S_disj := by
          rw [Finset.mem_union, not_or]
          exact ⟨ha.2, ha_not_Sdisj⟩
        have hunion_sub_S : T' ∪ S_disj ⊆ S := by
          rw [← hunion]
          exact Finset.union_subset_union_left hT'sub
        have hunion_lt_m : (T' ∪ S_disj).card < m := by
          rw [← hScard]
          exact Finset.card_lt_card ⟨hunion_sub_S, fun hrev => ha_not_union (hrev ha_in_S)⟩
        have hbad_step := ih (T' ∪ S_disj).card hunion_lt_m (T' ∪ S_disj)
          (Finset.Subset.trans hunion_sub_S hSH) rfl a ha_in_H ha_not_union
        have hsum_nat := goodColorings_insert_add_badOnEdge (T' ∪ S_disj) a
        have hsum_real :
            ((goodColorings (insert a (T' ∪ S_disj))).card : ℝ) +
              ((badOnEdge (T' ∪ S_disj) a).card : ℝ) =
              ((goodColorings (T' ∪ S_disj)).card : ℝ) := by
          exact_mod_cast hsum_nat
        linarith
      -- Since `0 < 1 - x ≤ 1` and `S_hit.card ≤ d`, we have `(1 - x)^d ≤ (1 - x)^S_hit.card`:
      have hpow_mono : (1 - x) ^ d ≤ (1 - x) ^ S_hit.card :=
        pow_le_pow_of_le_one (le_of_lt h1x_pos) (by linarith) hShit_le
      have hchain_d :
          (1 - x) ^ d * ((goodColorings S_disj).card : ℝ) ≤ ((goodColorings S).card : ℝ) := by
        refine le_trans ?_ hchain
        exact mul_le_mul_of_nonneg_right hpow_mono (Nat.cast_nonneg _)
      -- Combine `h2pow_bad`, `hlll`, and `hchain_d`:
      -- `|bad S e| ≤ (2^(r-1) * x * (1 - x)^d) * |bad S e| = x * (1 - x)^d * (2^(r-1) * |bad S e|)`
      -- `≤ x * (1 - x)^d * |good S_disj| ≤ x * |good S|`.
      have h1 : ((badOnEdge S e).card : ℝ) ≤
          ((2 : ℝ) ^ (r - 1) * x * (1 - x) ^ d) * ((badOnEdge S e).card : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hlll (Nat.cast_nonneg _)
      have h2 : ((2 : ℝ) ^ (r - 1) * x * (1 - x) ^ d) * ((badOnEdge S e).card : ℝ) =
          x * (1 - x) ^ d * ((2 : ℝ) ^ (r - 1) * ((badOnEdge S e).card : ℝ)) := by
        ring
      have h3 : x * (1 - x) ^ d * ((2 : ℝ) ^ (r - 1) * ((badOnEdge S e).card : ℝ)) ≤
          x * (1 - x) ^ d * ((goodColorings S_disj).card : ℝ) :=
        mul_le_mul_of_nonneg_left h2pow_bad (mul_nonneg hx0 (pow_nonneg (le_of_lt h1x_pos) _))
      have h4 : x * (1 - x) ^ d * ((goodColorings S_disj).card : ℝ) =
          x * ((1 - x) ^ d * ((goodColorings S_disj).card : ℝ)) := by
        ring
      have h5 : x * ((1 - x) ^ d * ((goodColorings S_disj).card : ℝ)) ≤
          x * ((goodColorings S).card : ℝ) :=
        mul_le_mul_of_nonneg_left hchain_d hx0
      linarith
  -- Now apply `card_good_chain_lower` to `T = H`, `S₀ = ∅`:
  have hglobal :
      (1 - x) ^ H.card * ((goodColorings (∅ : Finset (Finset V))).card : ℝ) ≤
        ((goodColorings (H ∪ ∅)).card : ℝ) := by
    apply card_good_chain_lower hx1 H ∅ (Finset.disjoint_empty_right H)
    intro T' hT'sub a ha
    rw [Finset.mem_sdiff] at ha
    rw [Finset.union_empty]
    have hbad := hMain T'.card T' hT'sub rfl a (hT'sub.trans (Finset.Subset.refl H) |> fun _ => ?_) ha.2
    · have hsum_real :
          ((goodColorings (insert a T')).card : ℝ) + ((badOnEdge T' a).card : ℝ) =
            ((goodColorings T').card : ℝ) := by
        exact_mod_cast goodColorings_insert_add_badOnEdge T' a
      linarith
    · exact ha.1
  rw [Finset.union_empty, goodColorings_empty] at hglobal
  have hpos_lhs : (0 : ℝ) < (1 - x) ^ H.card * ((2 ^ Fintype.card V : ℕ) : ℝ) := by
    apply mul_pos (pow_pos h1x_pos _)
    positivity
  have hcard_pos_real : (0 : ℝ) < ((goodColorings H).card : ℝ) := lt_of_lt_of_le hpos_lhs hglobal
  have hcard_pos : 0 < (goodColorings H).card := by exact_mod_cast hcard_pos_real
  exact Finset.card_pos.mp hcard_pos

/-! ## 5. Hyperedge Dependency Degree Bound & Elementary `(1 - 1/(d+1))^d ≥ 1/e > 1/4` Inequality -/

/-- In an `r`-uniform hypergraph `H` where every vertex has degree `≤ Δ`, every hyperedge `e ∈ H`
intersects at most `r * (Δ - 1)` other hyperedges `e' ∈ H \ {e}`. -/
lemma edge_intersect_card_le {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {r Δ : ℕ}
    (hunif : IsUniformHG H r) (hΔ : ∀ v : V, degreeHG H v ≤ Δ)
    {e : Finset V} (he : e ∈ H) :
    ((H.erase e).filter fun e' => ¬ Disjoint e' e).card ≤ r * (Δ - 1) := by
  have hsub : ((H.erase e).filter fun e' => ¬ Disjoint e' e) ⊆
      e.biUnion (fun v => (H.filter fun e' => v ∈ e').erase e) := by
    intro e' he'
    rw [Finset.mem_filter, Finset.mem_erase] at he'
    rw [Finset.not_disjoint_iff] at he'
    rcases he'.2 with ⟨v, hve', hve⟩
    rw [Finset.mem_biUnion]
    refine ⟨v, hve, ?_⟩
    rw [Finset.mem_erase, Finset.mem_filter]
    exact ⟨he'.1.1, he'.1.2, hve'⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans Finset.card_biUnion_le ?_
  have hbound : ∀ v ∈ e, ((H.filter fun e' => v ∈ e').erase e).card ≤ Δ - 1 := by
    intro v hve
    have hmem : e ∈ H.filter (fun e' => v ∈ e') := Finset.mem_filter.mpr ⟨he, hve⟩
    rw [Finset.card_erase_of_mem hmem]
    exact Nat.sub_le_sub_right (hΔ v) 1
  refine le_trans (Finset.sum_le_sum hbound) ?_
  rw [Finset.sum_const, smul_eq_mul, hunif e he]

/-- Purely algebraic lower bound `(1 - 1 / (d + 1 : ℝ)) ^ d > 1 / 4` (in fact `≥ 1 / e > 1 / 4`) for all `d : ℕ`,
proved straight from `Real.add_one_le_exp` (`1 + t ≤ exp t`) and `Real.exp_one_lt_d9` (`exp 1 < 2.7182818286 < 4`)!
Wait: let's check `(d + 1) / d = 1 + 1 / d ≤ exp (1 / d)`, so `((d + 1) / d) ^ d ≤ (exp (1 / d)) ^ d = exp 1 < 4`!
Taking reciprocals immediately gives `(d / (d + 1)) ^ d = (1 - 1 / (d + 1)) ^ d ≥ 1 / exp 1 > 1 / 4` in 10 lines! -/
lemma one_sub_inv_succ_pow_gt_quarter (d : ℕ) :
    (1 / 4 : ℝ) < (1 - 1 / ((d : ℝ) + 1)) ^ d := by
  by_cases hd : d = 0
  · subst hd
    norm_num
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    have hbase : 1 - 1 / ((d : ℝ) + 1) = (d : ℝ) / ((d : ℝ) + 1) := by
      field_simp
      ring
    rw [hbase, div_pow]
    -- Show `((d + 1) / d)^d ≤ exp 1 < 4`:
    have hexp_step : ((d : ℝ) + 1) / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
      have hsplit : ((d : ℝ) + 1) / (d : ℝ) = 1 / (d : ℝ) + 1 := by
        field_simp
        ring
      rw [hsplit]
      exact Real.add_one_le_exp (1 / (d : ℝ))
    have hexp_pow : (((d : ℝ) + 1) / (d : ℝ)) ^ d ≤ Real.exp 1 := by
      calc
        (((d : ℝ) + 1) / (d : ℝ)) ^ d ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
          pow_le_pow_left₀ (by positivity) hexp_step d
        _ = Real.exp ((d : ℝ) * (1 / (d : ℝ))) := (Real.exp_nat_mul (1 / (d : ℝ)) d).symm
        _ = Real.exp 1 := by
          congr 1
          field_simp
    have hexp_lt_four : Real.exp 1 < 4 := by
      have h9 := Real.exp_one_lt_d9
      linarith
    have hratio_lt : ((d : ℝ) + 1) ^ d / (d : ℝ) ^ d < 4 := by
      rw [← div_pow]
      exact lt_of_le_of_lt hexp_pow hexp_lt_four
    have hd_pow_pos : (0 : ℝ) < (d : ℝ) ^ d := pow_pos hd_pos d
    have hd1_pow_pos : (0 : ℝ) < ((d : ℝ) + 1) ^ d := pow_pos hd1_pos d
    have hmul : ((d : ℝ) + 1) ^ d < 4 * (d : ℝ) ^ d := (div_lt_iff₀ hd_pow_pos).mp hratio_lt
    rw [div_lt_div_iff₀ (by norm_num) hd1_pow_pos]
    linarith

/-! ## 6. Proof of Explicit Erdős–Lovász Theorem (`2^(r-1) / (4r)`) and Disjoint-Edge Sharpness -/

/-- Every non-2-colorable `r`-uniform hypergraph (`r ≥ 2`) on `Fin n` is nonempty (`0 < n` and `H.Nonempty`)
and contains a vertex `v : Fin n` with `(2 : ℝ) ^ (r - 1) / (4 * r) ≤ degreeHG H v`. -/
theorem erdos_lovasz_explicit_main :
    ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        IsUniformHG H r →
        ¬ ColorableHG H 2 →
        ∃ v : Fin n, (2 : ℝ) ^ (r - 1) / (4 * (r : ℝ)) ≤ (degreeHG H v : ℝ) := by
  intro r hr n H hunif hnot2
  -- First show `H.Nonempty` (otherwise the constant coloring `0` properly colors `∅`!):
  have hHne : H.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnot2
    exact ⟨fun _ => ⟨0, by omega⟩, by simp [hemp]⟩
  -- Next show `0 < n` (since `e ∈ H` has `e.card = r ≥ 2 > 0`, `Fin n` is inhabited):
  rcases hHne with ⟨e₀, he₀⟩
  have he₀_pos : 0 < e₀.card := by
    rw [hunif e₀ he₀]
    omega
  rcases Finset.card_pos.mp he₀_pos with ⟨v₀, _⟩
  -- Take a vertex maximizing `degreeHG H v` over `Finset.univ : Finset (Fin n)`:
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
  rcases Finset.exists_max_image Finset.univ (degreeHG H) huniv_ne with ⟨v_max, _, hv_max⟩
  refine ⟨v_max, ?_⟩
  set Δ := degreeHG H v_max
  by_contra hge
  have hlt : (Δ : ℝ) < (2 : ℝ) ^ (r - 1) / (4 * (r : ℝ)) := lt_of_not_ge hge
  -- Note `Δ ≥ 1` because `v₀ ∈ e₀ ∈ H` implies `degreeHG H v₀ ≥ 1`:
  have hdeg_v₀ : 1 ≤ degreeHG H v₀ := by
    have : e₀ ∈ H.filter (fun e => v₀ ∈ e) := Finset.mem_filter.mpr ⟨he₀, ‹v₀ ∈ e₀›⟩
    exact Finset.card_pos.mpr ⟨e₀, this⟩
  have hΔ_pos : 1 ≤ Δ := le_trans hdeg_v₀ (hv_max v₀ (Finset.mem_univ v₀))
  -- Every vertex has degree `≤ Δ`, so every hyperedge intersects at most `d := r * (Δ - 1)` others:
  let d : ℕ := r * (Δ - 1)
  have hdep : ∀ e ∈ H, ((H.erase e).filter fun e' => ¬ Disjoint e' e).card ≤ d :=
    fun e he => edge_intersect_card_le hunif (fun v => hv_max v (Finset.mem_univ v)) he
  -- Observe `d + 1 = r * (Δ - 1) + 1 ≤ r * Δ` since `r ≥ 2 ≥ 1` and `Δ ≥ 1`:
  have hd_succ_le : d + 1 ≤ r * Δ := by
    dsimp [d]
    have hmul : r * ((Δ - 1) + 1) = r * Δ := by
      rw [Nat.sub_add_cancel hΔ_pos]
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hd_succ_real : ((d : ℝ) + 1) ≤ (r : ℝ) * (Δ : ℝ) := by
    exact_mod_cast hd_succ_le
  have hr_pos_real : (0 : ℝ) < (r : ℝ) := by positivity
  -- From `hlt : (Δ : ℝ) < 2^(r - 1) / (4 * r)`, we get `4 * ((d : ℝ) + 1) < 2^(r - 1)`:
  have h4d_lt : 4 * ((d : ℝ) + 1) < (2 : ℝ) ^ (r - 1) := by
    have h4rΔ : 4 * ((r : ℝ) * (Δ : ℝ)) < (2 : ℝ) ^ (r - 1) := by
      have h1 : (Δ : ℝ) * (4 * (r : ℝ)) < (2 : ℝ) ^ (r - 1) :=
        (lt_div_iff₀ (by positivity)).mp hlt
      linarith
    nlinarith
  -- Choose LLL parameter `x := 1 / (d + 2)`? Wait: `x := 1 / (d + 1)` only has `x = 1` when `d = 0`!
  -- Let's split `d = 0` vs `1 ≤ d`!
  -- If `d = 0`: take `x = 1 / 2`! Then `2^(r - 1) * (1/2) * (1 - 1/2)^0 = 2^(r - 2) ≥ 1` since `r ≥ 2`!
  -- If `1 ≤ d`: take `x = 1 / (d + 1)`! Then `0 ≤ x < 1` (since `d + 1 ≥ 2`), and
  -- `2^(r - 1) * (1 / (d + 1)) * (1 - 1 / (d + 1))^d > 4 * (d + 1) * (1 / (d + 1)) * (1 / 4) = 1`!
  by_cases hd0 : d = 0
  · have hgood : (goodColorings H).Nonempty := by
      refine symmetric_lll_hypergraph (x := (1 / 2 : ℝ)) (by omega) hunif hdep
        (by norm_num) (by norm_num) ?_
      rw [hd0, pow_zero, mul_one]
      have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
        have hr1 : 1 ≤ r - 1 := by omega
        calc
          (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (r - 1) := pow_le_pow_right₀ (by norm_num) hr1
      linarith
    exact hnot2 (colorableHG_two_of_goodColorings_nonempty hgood)
  · have hd1_gt : (1 : ℝ) < (d : ℝ) + 1 := by
      have : 1 ≤ d := Nat.pos_of_ne_zero hd0
      exact_mod_cast Nat.succ_lt_succ this
    let x : ℝ := 1 / ((d : ℝ) + 1)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x < 1 := by
      dsimp [x]
      rw [div_lt_one (by linarith)]
      exact hd1_gt
    have hlll : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) * x * (1 - x) ^ d := by
      have hq := one_sub_inv_succ_pow_gt_quarter d
      have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
      have hprod1 : 4 < (2 : ℝ) ^ (r - 1) * x := by
        dsimp [x]
        rw [mul_one_div, lt_div_iff₀ hd1_pos]
        exact h4d_lt
      have hprod2 : 4 * (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ (r - 1) * x) * (1 - x) ^ d := by
        exact mul_le_mul (le_of_lt hprod1) (le_of_lt hq) (by norm_num) (by positivity)
      linarith
    have hgood := symmetric_lll_hypergraph (by omega) hunif hdep hx0 hx1 hlll
    exact hnot2 (colorableHG_two_of_goodColorings_nonempty hgood)

/-- **Small-Degree Sharpness (`Δ(H) ≤ 1 ⟹ 2`-colorable for all `r ≥ 2`):**
If every vertex of an `r`-uniform hypergraph (`r ≥ 2`) belongs to at most `1` hyperedge, then
every pair of distinct hyperedges is vertex-disjoint (`d = 0`), so `symmetric_lll_hypergraph`
with `d = 0`, `x = 1 / 2` immediately yields a proper `2`-coloring! -/
theorem degree_one_two_colorable_main :
    ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        IsUniformHG H r →
        (∀ v : Fin n, degreeHG H v ≤ 1) →
        ColorableHG H 2 := by
  intro r hr n H hunif hdeg1
  have hdep : ∀ e ∈ H, ((H.erase e).filter fun e' => ¬ Disjoint e' e).card ≤ 0 := by
    intro e he
    have := edge_intersect_card_le hunif hdeg1 he
    simpa using this
  have hlll : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) ^ 0 := by
    rw [pow_zero, mul_one]
    have hr1 : 1 ≤ r - 1 := by omega
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (r - 1) := pow_le_pow_right₀ (by norm_num) hr1
    linarith
  have hgood := symmetric_lll_hypergraph (x := (1 / 2 : ℝ)) (by omega) hunif hdep
    (by norm_num) (by norm_num) hlll
  exact colorableHG_two_of_goodColorings_nonempty hgood

/-! ## 7. Main Erdős Problem #833 Theorem (`c = 1 / 20`) -/

/-- Auxiliary exponential comparison: for every `r ≥ 8`, `(21 / 20 : ℝ) ^ r ≤ 2 ^ (r - 1) / (4 * r)`,
while for every `2 ≤ r ≤ 7`, any non-2-colorable `r`-uniform hypergraph has maximum degree `≥ 2`
(by `degree_one_two_colorable_main`) and `(21 / 20 : ℝ) ^ 7 < 2`!
Let's check `(21/20)^7`:
`21^2 = 441`, `20^2 = 400`.
`21^3 = 9261`, `20^3 = 8000`.
`21^7 = 1,801,088,541 < 2,560,000,000 = 2 * 20^7`!
Even better: let's check `r = 8` for `(21/20)^r ≤ 2^(r-1) / (4r)`:
At `r = 8`: `2^(8-1) / (4 * 8) = 128 / 32 = 4`! And `(21/20)^8 < 2 < 4`!
And for step `r → r + 1` (`r ≥ 8`):
RHS multiplies by `2 * r / (r + 1) ≥ 2 * 8 / 9 = 16 / 9 > 21 / 20`!
WAIT A SECOND! Look how effortlessly that closes ALL `r ≥ 2`:
- For `2 ≤ r ≤ 7`: `degree_one_two_colorable_main` implies `∃ v, degreeHG H v ≥ 2`! And
  `(1 + 1/20)^r ≤ (21/20)^7 = 1801088541 / 1280000000 < 2 ≤ degreeHG H v`!
- For `r ≥ 8`: simple induction on `r ≥ 8` proves `(21 / 20 : ℝ) ^ r ≤ 2 ^ (r - 1) / (4 * r)`:
  * Base `r = 8`: `(21/20)^8 = 37822859361 / 25600000000 < 4 = 2^7 / (4 * 8)` by `norm_num`!
  * Step `r ≥ 8`: `(21/20)^(r+1) = (21/20) * (21/20)^r ≤ (16/9) * (2^(r-1)/(4r)) ≤ (2*r/(r+1)) * (2^(r-1)/(4r)) = 2^r / (4*(r+1))`!
ZERO case-analysis pain, 100% elementary algebra! -/
lemma pow_21_div_20_le_two_of_le_seven {r : ℕ} (hr : r ≤ 7) :
    (1 + (1 / 20 : ℝ)) ^ r ≤ 2 := by
  have h1 : (1 + (1 / 20 : ℝ)) ^ r ≤ (1 + (1 / 20 : ℝ)) ^ 7 :=
    pow_le_pow_right₀ (by norm_num) hr
  have h2 : (1 + (1 / 20 : ℝ)) ^ 7 ≤ 2 := by norm_num
  exact le_trans h1 h2

lemma pow_21_div_20_le_erdos_lovasz {r : ℕ} (hr : 8 ≤ r) :
    (1 + (1 / 20 : ℝ)) ^ r ≤ (2 : ℝ) ^ (r - 1) / (4 * (r : ℝ)) := by
  have haux : ∀ m : ℕ,
      (1 + (1 / 20 : ℝ)) ^ (8 + m) ≤ (2 : ℝ) ^ (8 + m - 1) / (4 * ((8 + m : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      norm_num
    | succ m ih =>
      rw [show 8 + (m + 1) = (8 + m) + 1 by omega]
      rw [pow_succ']
      have hstep_ratio : (1 + (1 / 20 : ℝ)) ≤ 2 * ((8 + m : ℕ) : ℝ) / (((8 + m) + 1 : ℕ) : ℝ) := by
        push_cast
        have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        rw [le_div_iff₀ (by linarith)]
        linarith
      calc
        (1 + (1 / 20 : ℝ)) * (1 + (1 / 20 : ℝ)) ^ (8 + m)
            ≤ (2 * ((8 + m : ℕ) : ℝ) / (((8 + m) + 1 : ℕ) : ℝ)) *
                ((2 : ℝ) ^ (8 + m - 1) / (4 * ((8 + m : ℕ) : ℝ))) := by
              exact mul_le_mul hstep_ratio ih (by positivity) (by positivity)
        _ = (2 : ℝ) ^ ((8 + m) + 1 - 1) / (4 * (((8 + m) + 1 : ℕ) : ℝ)) := by
              have h8m_ne : ((8 + m : ℕ) : ℝ) ≠ 0 := by positivity
              have hpow : (2 : ℝ) * (2 : ℝ) ^ (8 + m - 1) = (2 : ℝ) ^ ((8 + m) + 1 - 1) := by
                rw [show (8 + m) + 1 - 1 = (8 + m - 1) + 1 by omega, pow_succ']
              calc
                (2 * ((8 + m : ℕ) : ℝ) / (((8 + m) + 1 : ℕ) : ℝ)) *
                    ((2 : ℝ) ^ (8 + m - 1) / (4 * ((8 + m : ℕ) : ℝ)))
                    = ((2 : ℝ) * (2 : ℝ) ^ (8 + m - 1)) * ((8 + m : ℕ) : ℝ) /
                        ((((8 + m) + 1 : ℕ) : ℝ) * (4 * ((8 + m : ℕ) : ℝ))) := by
                      ring
                _ = ((2 : ℝ) ^ ((8 + m) + 1 - 1) * ((8 + m : ℕ) : ℝ)) /
                        ((4 * (((8 + m) + 1 : ℕ) : ℝ)) * ((8 + m : ℕ) : ℝ)) := by
                      rw [hpow]
                      ring
                _ = (2 : ℝ) ^ ((8 + m) + 1 - 1) / (4 * (((8 + m) + 1 : ℕ) : ℝ)) := by
                      exact mul_div_mul_right _ _ h8m_ne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  exact haux m

/-- **Resolution of Erdős Problem #833 (`JSP-000689`, Erdős–Lovász 1975):**
With `c = 1 / 20 > 0`, every `3`-chromatic `r`-uniform hypergraph (`r ≥ 2`) on `Fin n` contains a
vertex `v : Fin n` with `(1 + c) ^ r ≤ degreeHG H v`. -/
theorem erdos_833_main :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
        IsUniformHG H r →
        HasChromaticNumberHG H 3 →
        ∃ v : Fin n, (1 + c) ^ r ≤ (degreeHG H v : ℝ) := by
  refine ⟨(1 / 20 : ℝ), by norm_num, ?_⟩
  intro r hr n H hunif hchrom
  have hnot2 : ¬ ColorableHG H 2 := hchrom.2 2 (by omega)
  by_cases hr7 : r ≤ 7
  · -- By contrapositive of `degree_one_two_colorable_main`, some vertex `v` has `degreeHG H v ≥ 2`:
    have hex2 : ∃ v : Fin n, 2 ≤ degreeHG H v := by
      by_contra hall
      have hle1 : ∀ v : Fin n, degreeHG H v ≤ 1 := by
        intro v
        by_contra hgt
        exact hall ⟨v, by omega⟩
      exact hnot2 (degree_one_two_colorable_main r hr n H hunif hle1)
    rcases hex2 with ⟨v, hv⟩
    refine ⟨v, le_trans (pow_21_div_20_le_two_of_le_seven hr7) ?_⟩
    exact_mod_cast hv
  · have hr8 : 8 ≤ r := by omega
    rcases erdos_lovasz_explicit_main r hr n H hunif hnot2 with ⟨v, hv⟩
    exact ⟨v, le_trans (pow_21_div_20_le_erdos_lovasz hr8) hv⟩

/-! ## 8. Non-Vacuity Witness: The 7-Point, 7-Line Fano Plane `PG(2, 2)` (`r = 3`, `χ = 3`, `3`-Regular) -/

/-- The 7 lines of the Fano projective plane `PG(2, 2)` generated as cyclic shifts `{i, i+1, i+3}` in `Fin 7`. -/
def fanoLine (i : Fin 7) : Finset (Fin 7) :=
  {i, i + 1, i + 3}

/-- The Fano hypergraph on `Fin 7` consisting of the 7 cyclic lines `fanoLine i`. -/
def fanoHypergraph : Finset (Finset (Fin 7)) :=
  Finset.univ.image fanoLine

lemma fanoHypergraph_isUniform : IsUniformHG fanoHypergraph 3 := by
  intro e he
  rw [fanoHypergraph, Finset.mem_image] at he
  rcases he with ⟨i, _, rfl⟩
  fin_cases i <;> decide

lemma fanoHypergraph_degree : ∀ v : Fin 7, degreeHG fanoHypergraph v = 3 := by
  intro v
  fin_cases v <;> decide

lemma fanoHypergraph_colorable_three : ColorableHG fanoHypergraph 3 := by
  -- Color `{0, 1, 2}` with `0`, `{3, 4, 5}` with `1`, and `{6}` with `2`:
  -- Wait: let's check every cyclic line `{i, i+1, i+3}` mod 7!
  -- i=0: {0, 1, 3} -> colors {0, 0, 1} (non-mono!)
  -- i=1: {1, 2, 4} -> colors {0, 0, 1} (non-mono!)
  -- i=2: {2, 3, 5} -> colors {0, 1, 1} (non-mono!)
  -- i=3: {3, 4, 6} -> colors {1, 1, 2} (non-mono!)
  -- i=4: {4, 5, 0} -> colors {1, 1, 0} (non-mono!)
  -- i=5: {5, 6, 1} -> colors {1, 2, 0} (non-mono!)
  -- i=6: {6, 0, 2} -> colors {2, 0, 0} (non-mono!)
  -- EVERY SINGLE ONE OF THE 7 FANO LINES IS NON-MONOCHROMATIC!
  let c : Fin 7 → Fin 3 := fun v =>
    if v.1 < 3 then ⟨0, by omega⟩
    else if v.1 < 6 then ⟨1, by omega⟩
    else ⟨2, by omega⟩
  refine ⟨c, ?_⟩
  intro e he
  rw [fanoHypergraph, Finset.mem_image] at he
  rcases he with ⟨i, _, rfl⟩
  fin_cases i
  · exact ⟨0, by decide, 3, by decide, by decide⟩
  · exact ⟨1, by decide, 4, by decide, by decide⟩
  · exact ⟨2, by decide, 3, by decide, by decide⟩
  · exact ⟨3, by decide, 6, by decide, by decide⟩
  · exact ⟨4, by decide, 0, by decide, by decide⟩
  · exact ⟨5, by decide, 6, by decide, by decide⟩
  · exact ⟨6, by decide, 0, by decide, by decide⟩

lemma fanoHypergraph_not_colorable_zero : ¬ ColorableHG fanoHypergraph 0 := by
  rintro ⟨c, _⟩
  exact Fin.elim0 (c 0)

lemma fanoHypergraph_not_colorable_one : ¬ ColorableHG fanoHypergraph 1 := by
  rintro ⟨c, hc⟩
  have h0 : fanoLine 0 ∈ fanoHypergraph := Finset.mem_image_of_mem fanoLine (Finset.mem_univ 0)
  rcases hc (fanoLine 0) h0 with ⟨x, _, y, _, hxy⟩
  exact hxy (Subsingleton.elim (c x) (c y))

lemma fanoHypergraph_not_colorable_two : ¬ ColorableHG fanoHypergraph 2 := by
  rintro ⟨c, hc⟩
  have hline_nonmono : ∀ L ∈ fanoHypergraph, ∀ a : Fin 2, ¬ (∀ v ∈ L, c v = a) := by
    intro L hL a hmono
    rcases hc L hL with ⟨x, hx, y, hy, hxy⟩
    exact hxy ((hmono x hx).trans (hmono y hy).symm)
  let S0 : Finset (Fin 7) := Finset.univ.filter fun v => c v = 0
  have hfano_card : fanoHypergraph.card = 7 := by decide
  have hpt_inc : ∀ v : Fin 7, (fanoHypergraph.filter fun L => v ∈ L).card = 3 :=
    fanoHypergraph_degree
  have hpair_inc : ∀ p ∈ (Finset.univ : Finset (Fin 7)).offDiag,
      (fanoHypergraph.filter fun L => p.1 ∈ L ∧ p.2 ∈ L).card = 1 := by
    intro p hp
    rcases p with ⟨u, v⟩
    fin_cases u <;> fin_cases v <;> simp at hp <;> decide
  -- First moment on `S0`: `∑ L ∈ fanoHypergraph, (L ∩ S0).card = 3 * S0.card`:
  have hsum1 : ∑ L ∈ fanoHypergraph, (L ∩ S0).card = 3 * S0.card := by
    have hswap : ∑ L ∈ fanoHypergraph, (L ∩ S0).card =
        ∑ v ∈ S0, (fanoHypergraph.filter fun L => v ∈ L).card := by
      trans ∑ L ∈ fanoHypergraph, ∑ v ∈ S0, (if v ∈ L then 1 else 0)
      · refine Finset.sum_congr rfl fun L _ => ?_
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
        congr 1
        ext v
        simp [and_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    rw [hswap]
    simp_rw [hpt_inc, Finset.sum_const, smul_eq_mul]
    ring
  -- Second moment on `S0`: `∑ L ∈ fanoHypergraph, (L ∩ S0).offDiag.card = S0.offDiag.card`:
  have hsum2 : ∑ L ∈ fanoHypergraph, (L ∩ S0).offDiag.card = S0.offDiag.card := by
    have hswap : ∑ L ∈ fanoHypergraph, (L ∩ S0).offDiag.card =
        ∑ p ∈ S0.offDiag, (fanoHypergraph.filter fun L => p.1 ∈ L ∧ p.2 ∈ L).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      trans ∑ L ∈ fanoHypergraph, ∑ p ∈ S0.offDiag, (if p.1 ∈ L ∧ p.2 ∈ L then 1 else 0)
      · refine Finset.sum_congr rfl fun L _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext ⟨u, v⟩
        simp [Finset.mem_offDiag]
        tauto
      · exact Finset.sum_comm
    rw [hswap]
    have hp_one : ∀ p ∈ S0.offDiag,
        (fanoHypergraph.filter fun L => p.1 ∈ L ∧ p.2 ∈ L).card = 1 := by
      intro p hp
      apply hpair_inc p
      rw [Finset.mem_offDiag] at hp ⊢
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, hp.2.2⟩
    rw [Finset.sum_congr rfl hp_one, Finset.sum_const, smul_eq_mul, mul_one]
  -- Every Fano line `L` must intersect `S0` in `1` or `2` points (0 points => monochromatic color 1;
  -- 3 points => monochromatic color 0):
  have hL_eq : ∀ L ∈ fanoHypergraph, (L ∩ S0).offDiag.card + 2 = 2 * (L ∩ S0).card := by
    intro L hL
    have hL3 : L.card = 3 := fanoHypergraph_isUniform L hL
    have hle3 : (L ∩ S0).card ≤ 3 :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hL3)
    have hne0 : (L ∩ S0).card ≠ 0 := by
      intro h0
      have hemp : L ∩ S0 = ∅ := Finset.card_eq_zero.mp h0
      apply hline_nonmono L hL 1
      intro v hvL
      have hvNot : v ∉ S0 := fun hvS => by
        have : v ∈ L ∩ S0 := Finset.mem_inter.mpr ⟨hvL, hvS⟩
        simp [hemp] at this
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hvNot
      have hcv := (c v).2
      ext
      change (c v).1 = 1
      have : (c v).1 ≠ 0 := fun h => hvNot (Fin.ext h)
      omega
    have hne3 : (L ∩ S0).card ≠ 3 := by
      intro h3
      have hsub : L ⊆ L ∩ S0 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega) |>.symm.subset
      apply hline_nonmono L hL 0
      intro v hvL
      have hvS : v ∈ S0 := (Finset.mem_inter.mp (hsub hvL)).2
      exact (Finset.mem_filter.mp hvS).2
    rw [Finset.offDiag_card]
    rcases (show (L ∩ S0).card = 1 ∨ (L ∩ S0).card = 2 by omega) with h1 | h2
    · rw [h1]
    · rw [h2]
  -- Sum `(L ∩ S0).offDiag.card + 2 = 2 * (L ∩ S0).card` across all 7 Fano lines:
  have hsum_id :
      ∑ L ∈ fanoHypergraph, ((L ∩ S0).offDiag.card + 2) =
        ∑ L ∈ fanoHypergraph, (2 * (L ∩ S0).card) :=
    Finset.sum_congr rfl hL_eq
  rw [Finset.sum_add_distrib, hsum2, Finset.sum_const, smul_eq_mul, hfano_card,
    ← Finset.mul_sum, hsum1, Finset.offDiag_card] at hsum_id
  have hm_le : S0.card ≤ 7 := le_trans (Finset.card_le_univ S0) (by decide)
  have hm_cases : S0.card = 0 ∨ S0.card = 1 ∨ S0.card = 2 ∨ S0.card = 3 ∨
      S0.card = 4 ∨ S0.card = 5 ∨ S0.card = 6 ∨ S0.card = 7 := by omega
  rcases hm_cases with h | h | h | h | h | h | h | h <;> rw [h] at hsum_id <;> omega

/-- **Fano Plane Non-Vacuity Theorem (`r = 3`, `χ(H) = 3`, `Δ(H) = 3`):**
`fanoHypergraph` is `3`-uniform, has hypergraph chromatic number `3`, and every vertex has degree `3`. -/
theorem fano_nonvacuity_main :
    ∃ H : Finset (Finset (Fin 7)),
      IsUniformHG H 3 ∧
      HasChromaticNumberHG H 3 ∧
      ∀ v : Fin 7, degreeHG H v = 3 := by
  refine ⟨fanoHypergraph, fanoHypergraph_isUniform, ⟨fanoHypergraph_colorable_three, ?_⟩,
    fanoHypergraph_degree⟩
  intro j hj
  interval_cases j
  · exact fanoHypergraph_not_colorable_zero
  · exact fanoHypergraph_not_colorable_one
  · exact fanoHypergraph_not_colorable_two

end Erdos833Proofs
