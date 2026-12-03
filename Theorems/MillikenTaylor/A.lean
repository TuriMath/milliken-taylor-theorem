import Mathlib

/-!
# Milliken–Taylor theorem — statement A (Noether)

Source: Wikipedia, "Milliken–Taylor theorem" (read 2026-12-03); K. R. Milliken (1975),
A. D. Taylor (1976); Hindman–Strauss, *Algebra in the Stone–Čech Compactification*, §18.
Issue: TuriMath/milliken-taylor-theorem#1.
-/

namespace TuriMath.MillikenTaylor.A

/-- `[ℕ]^k` with `ℕ = {1, 2, 3, …}`: the `k`-element finite sets of positive integers.
ℕ-valued `Finset` with a positivity condition, not `ℕ+`, because `ℕ+` has no `0` and so
no `Finset.sum`. -/
def KSubsets (k : ℕ) : Type :=
  {s : Finset ℕ // s.card = k ∧ ∀ x ∈ s, 0 < x}

/-- The set `{∑_{t∈α_1} a_t, …, ∑_{t∈α_k} a_t}` (a `Finset`, so repeated sums collapse). -/
def sumSet {k : ℕ} (a : ℕ → ℕ) (α : Fin k → Finset ℕ) : Finset ℕ :=
  Finset.univ.image fun j => ∑ t ∈ α j, a t

/-- `α_1 < ⋯ < α_k` in `𝒫_f(ℕ)`: each `α_j` is a nonempty finite set of indices, and
`max α_i < min α_j` whenever `i < j`. With nonempty sets, `max α_i < min α_j` is the same as
"every element of `α_i` is below every element of `α_j`", which is what we write (no `max'`
proof terms). The chain `α_1 < ⋯ < α_k` is stated for all pairs `i < j`; since the order is
transitive this is the same as the consecutive chain. -/
def IsBlockChain {k : ℕ} (α : Fin k → Finset ℕ) : Prop :=
  (∀ j, (α j).Nonempty) ∧ ∀ i j : Fin k, i < j → ∀ x ∈ α i, ∀ y ∈ α j, x < y

/-- **Milliken–Taylor theorem.**

Source → Lean, line by line:
* "k > 0" → `0 < k`.
* "[S]^k the k-element subsets", "[ℕ]^k" → `KSubsets k`; ℕ is `{1,2,3,…}` (issue note:
  Hindman–Strauss convention, so `k = 1` is Hindman's theorem).
* "any finite partition [ℕ]^k = C_1 ∪ ⋯ ∪ C_r" → a colouring `c : KSubsets k → Fin r`
  (`C_i = c⁻¹ {i}`; pieces may be empty). Any `r : ℕ`; for `r = 0` there is no colouring of the
  nonempty set `[ℕ]^k`, matching that no partition into 0 pieces exists.
* "there exist some i ≤ r" → `∃ i : Fin r`.
* "a sequence ⟨a_n⟩_{n=0}^∞ ⊂ ℕ" → `a : ℕ → ℕ` with `∀ n, 0 < a n` (values positive, indices
  from 0; not required injective or monotone).
* "α_1, ⋯, α_k ∈ 𝒫_f(ℕ) and α_1 < ⋯ < α_k" → `α : Fin k → Finset ℕ` with `IsBlockChain α`
  (nonempty, since `max`/`min` must exist; indices are in ℕ including 0).
* "{∑_{t∈α_1} a_t, …, ∑_{t∈α_k} a_t}" → `sumSet a α`.
* "[FS(⟨a_n⟩)]^k_< ⊂ C_i" → for every such `α`, `sumSet a α` is a member of `[ℕ]^k`
  (it has exactly `k` elements, all positive: the `h` in `∃ h`) and has colour `i`.
  So the `k` sums are pairwise distinct; this content of "⊂ [ℕ]^k" is kept. -/
def Statement : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (r : ℕ) (c : KSubsets k → Fin r),
    ∃ (i : Fin r) (a : ℕ → ℕ), (∀ n, 0 < a n) ∧
      ∀ α : Fin k → Finset ℕ, IsBlockChain α →
        ∃ h : (sumSet a α).card = k ∧ ∀ x ∈ sumSet a α, 0 < x,
          c ⟨sumSet a α, h⟩ = i

/-! ## Sanity section

Hypotheses: `0 < k` and a colouring `c : KSubsets k → Fin r`. They hold at once. -/

/-- `k = 1`, `r = 1`: the hypotheses are jointly satisfiable. -/
example : ∃ (k r : ℕ) (_ : KSubsets k → Fin r), 0 < k :=
  ⟨1, 1, fun _ => 0, Nat.one_pos⟩

/-- For every `k`, `[ℕ]^k` is nonempty (`{1, …, k}`), so no colouring into `Fin 0` exists:
the `r = 0` case is vacuous, as for partitions. -/
example (k : ℕ) : Nonempty (KSubsets k) :=
  ⟨⟨Finset.Icc 1 k, by simp, fun x hx => by simp at hx; omega⟩⟩

/-- A block chain exists for every `k` (`α_j = {j}`), so the conclusion is not vacuous. -/
example (k : ℕ) : IsBlockChain (fun j : Fin k => ({(j : ℕ)} : Finset ℕ)) :=
  ⟨fun _ => Finset.singleton_nonempty _, fun i j hij x hx y hy => by
    simp only [Finset.mem_singleton] at hx hy; subst hx hy; exact hij⟩

/-- The positivity of `a` matters: with `a = 0` and `k = 2`, the two sums coincide, so the
sum set is not a 2-set. -/
example : (sumSet (fun _ => 0) (fun j : Fin 2 => ({(j : ℕ)} : Finset ℕ))).card ≠ 2 := by
  decide

end TuriMath.MillikenTaylor.A
