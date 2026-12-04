# Milliken–Taylor theorem

For every `k > 0` and every finite colouring of the `k`-element subsets of the positive integers, there are a colour `i` and a sequence `a : ℕ → ℕ` of positive integers such that for all finite nonempty index sets `α_1 < ⋯ < α_k` (every element of `α_i` below every element of `α_j` for `i < j`), the set `{∑_{t∈α_1} a_t, …, ∑_{t∈α_k} a_t}` has exactly `k` elements and has colour `i`. For `k = 1` this is Hindman's theorem.

**Source:** Wikipedia, "Milliken–Taylor theorem"; K. R. Milliken, *J. Combin. Theory Ser. A* 18 (1975) 276–290; A. D. Taylor, *J. Combin. Theory Ser. A* 21 (1976) 137–146; Hindman and Strauss, *Algebra in the Stone–Čech Compactification*, §18.
**Status:** verified, Tier 3.

## What is checked

`Theorems/MillikenTaylor/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.
The proof is carried out on `B` and transported to `A` through `Equiv.lean`.

## Proof

An ultrafilter proof. Take an idempotent ultrafilter `p` on the positive integers (from Mathlib's Hindman file). Define iterated `p`-largeness (a `k`-fold `p`-limit) and use the ultrafilter pigeonhole principle to pick the colour `i`. Then build the sequence inductively, keeping an invariant (Hindman's `A*` trick) over all block chains in the prefix built so far; at each step a finite intersection of `p`-large sets supplies the next term. In the reversed list the sums are automatically strictly decreasing, so the `k` sums are distinct without extra work.

Main Mathlib lemmas: `Hindman.exists_idempotent_ultrafilter_le_FS`, `Ultrafilter.eventually_add`, `Ultrafilter.eventually_not`, `Filter.eventually_all_finite`, `List.finite_length_le`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
