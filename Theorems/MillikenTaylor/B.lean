import Mathlib

/-!
# Milliken–Taylor theorem: statement B (Gauss, blind to A)

Source (Wikipedia, "Milliken–Taylor theorem"; Milliken 1975, Taylor 1976; Hindman–Strauss §18):
for any finite partition `[ℕ]^k = C_1 ∪ ⋯ ∪ C_r` there are `i ≤ r` and a sequence `⟨a_n⟩` in `ℕ`
with `[FS(⟨a_n⟩)]^k_< ⊆ C_i`.

Elementary phrasing used here: the partition is a colouring, the sequence is a function
`a : ℕ → ℕ`, and the chain `α_1 < ⋯ < α_k` is a function `α : Fin k → Finset ℕ`.

Line-by-line mapping (source → Lean):
* "k > 0"                                   → `∀ k : ℕ, 0 < k → …`
* "finite partition [ℕ]^k = C_1 ∪ ⋯ ∪ C_r"  → `∀ r : ℕ, ∀ c : Finset ℕ → Fin r`: `C_i = {s ∈ [ℕ]^k | c s = i}`.
  `c` is also given values on finsets that are not k-sets of positive integers; those values are
  never used, because the conclusion only applies `c` to k-element sets of positive integers.
  (r = 0 is no partition of the nonempty `[ℕ]^k`, and here there is no `c : Finset ℕ → Fin 0` either.)
* "there exist some i ≤ r"                   → `∃ i : Fin r`
* "a sequence ⟨a_n⟩_{n=0}^∞ ⊂ ℕ"             → `∃ a : ℕ → ℕ, (∀ n, 0 < a n)`; ℕ = positive integers
  (Hindman–Strauss convention, issue note), indices n = 0, 1, 2, … .
* "α_1, ⋯, α_k ∈ 𝒫_f(ℕ)"                     → `α : Fin k → Finset ℕ` with `∀ j, (α j).Nonempty`
  (max α, min β must exist, so 𝒫_f means nonempty finite sets; members are indices n ≥ 0).
* "α_1 < ⋯ < α_k", where α < β ⇔ max α < min β → `∀ j₁ j₂, j₁ < j₂ → ∀ x ∈ α j₁, ∀ y ∈ α j₂, x < y`
  (for nonempty finite sets, "every element of α is below every element of β" is max α < min β).
* "{ ∑_{t∈α_1} a_t, …, ∑_{t∈α_k} a_t }"       → `Finset.univ.image (fun j => ∑ t ∈ α j, a t)`
* "… ⊂ C_i ⊆ [ℕ]^k"                          → the k sums are pairwise distinct
  (`Function.Injective (fun j => ∑ t ∈ α j, a t)`, so the image has exactly k elements; it consists
  of positive integers since every `a n > 0`) and `c (that set) = i`.
-/

namespace TuriMath.MillikenTaylor.B

/-- The k sums `∑_{t ∈ α_j} a_t` for a chain `α : Fin k → Finset ℕ`. -/
def sums {k : ℕ} (a : ℕ → ℕ) (α : Fin k → Finset ℕ) : Fin k → ℕ :=
  fun j => ∑ t ∈ α j, a t

/-- `α_1 < ⋯ < α_k` in 𝒫_f(ℕ): all nonempty, and each block lies entirely below the next. -/
def IsChain {k : ℕ} (α : Fin k → Finset ℕ) : Prop :=
  (∀ j, (α j).Nonempty) ∧ ∀ j₁ j₂ : Fin k, j₁ < j₂ → ∀ x ∈ α j₁, ∀ y ∈ α j₂, x < y

/-- **Milliken–Taylor theorem.** For every `k > 0` and every colouring of finite sets of naturals
with `r` colours, there are a colour `i` and a sequence of positive integers `a` such that for every
chain `α_1 < ⋯ < α_k` of nonempty finite index sets, the k block sums are pairwise distinct and the
k-element set they form has colour `i`. -/
def Statement : Prop :=
  ∀ k : ℕ, 0 < k → ∀ r : ℕ, ∀ c : Finset ℕ → Fin r,
    ∃ i : Fin r, ∃ a : ℕ → ℕ, (∀ n, 0 < a n) ∧
      ∀ α : Fin k → Finset ℕ, IsChain α →
        Function.Injective (sums a α) ∧ c (Finset.univ.image (sums a α)) = i

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- A chain for k = 2: α_1 = {0} < α_2 = {1, 2}. -/
example : IsChain (k := 2) ![{0}, {1, 2}] := by
  refine ⟨by decide, ?_⟩
  decide

/-- A chain for k = 3: {0, 1} < {2} < {3, 5}. -/
example : IsChain (k := 3) ![{0, 1}, {2}, {3, 5}] := by
  refine ⟨by decide, ?_⟩
  decide

/-- A colouring with r = 2 exists (parity of the size), so the quantifiers are not vacuous. -/
example : ∃ c : Finset ℕ → Fin 2, c {1, 2} ≠ c {1} := ⟨fun s => ⟨s.card % 2, Nat.mod_lt _ (by norm_num)⟩, by decide⟩

/-- A positive sequence: a_n = 2^n. -/
example : ∀ n, 0 < (fun n : ℕ => 2 ^ n) n := fun n => by positivity

/-! ## Concrete checks -/

/-- a_n = 2^n, chain {0} < {1, 2}: the sums are 1 and 2 + 4 = 6, so the 2-set is {1, 6}. -/
example : Finset.univ.image (sums (fun n => 2 ^ n) (k := 2) ![{0}, {1, 2}]) = {1, 6} := by decide

/-- With a_n = 2^n the sums are distinct for this chain. -/
example : Function.Injective (sums (fun n => 2 ^ n) (k := 2) ![{0}, {1, 2}]) := by decide

/-- The distinctness clause has content: with every a_n = 1, the chain {0, 1} < {2, 3} gives
sums 2 and 2, which is not a 2-element set. So the constant sequence 1 never witnesses k = 2. -/
example : ¬ Function.Injective (sums (fun _ => 1) (k := 2) ![{0, 1}, {2, 3}]) := by decide

/-- Non-chains are excluded: {0, 2} and {1} overlap in range, 2 > 1. -/
example : ¬ IsChain (k := 2) ![{0, 2}, {1}] := by
  rintro ⟨-, h⟩
  exact absurd (h 0 1 (by decide) 2 (by decide) 1 (by decide)) (by decide)

end TuriMath.MillikenTaylor.B
