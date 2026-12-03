import Mathlib
import Theorems.MillikenTaylor.A
import Theorems.MillikenTaylor.B

namespace TuriMath.MillikenTaylor

open Finset

lemma sumSet_eq {k : ℕ} (a : ℕ → ℕ) (α : Fin k → Finset ℕ) :
    A.sumSet a α = univ.image (B.sums a α) := rfl

lemma isChain_iff {k : ℕ} (α : Fin k → Finset ℕ) : A.IsBlockChain α ↔ B.IsChain α := Iff.rfl

lemma sums_pos {k : ℕ} {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) {α : Fin k → Finset ℕ}
    (hα : B.IsChain α) (j : Fin k) : 0 < B.sums a α j := by
  obtain ⟨t, ht⟩ := hα.1 j
  exact lt_of_lt_of_le (ha t) (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) ht)

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA k hk r c
    obtain ⟨i, a, ha, h⟩ := hA k hk r (fun s => c s.1)
    refine ⟨i, a, ha, fun α hα => ?_⟩
    obtain ⟨⟨hcard, _⟩, hc⟩ := h α hα
    refine ⟨?_, hc⟩
    have : (univ.image (B.sums a α)).card = (univ : Finset (Fin k)).card := by
      rw [← sumSet_eq, hcard]; simp
    have := Finset.card_image_iff.mp this
    intro x y hxy
    exact this (Finset.mem_coe.mpr (Finset.mem_univ x)) (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy
  · intro hB k hk r c
    have hne : (⟨Finset.Icc 1 k, by simp, fun x hx => by simp at hx; omega⟩ : A.KSubsets k)
        = ⟨Finset.Icc 1 k, by simp, fun x hx => by simp at hx; omega⟩ := rfl
    classical
    let d : Finset ℕ → Fin r := fun s =>
      if h : s.card = k ∧ ∀ x ∈ s, 0 < x then c ⟨s, h⟩
      else c ⟨Finset.Icc 1 k, by simp, fun x hx => by simp at hx; omega⟩
    obtain ⟨i, a, ha, h⟩ := hB k hk r d
    refine ⟨i, a, ha, fun α hα => ?_⟩
    obtain ⟨hinj, hc⟩ := h α hα
    have hcard : (A.sumSet a α).card = k := by
      rw [sumSet_eq, Finset.card_image_of_injective _ hinj]; simp
    have hpos : ∀ x ∈ A.sumSet a α, 0 < x := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact sums_pos ha hα j
    refine ⟨⟨hcard, hpos⟩, ?_⟩
    have := hc
    simp only [d, sumSet_eq] at this ⊢
    rw [dif_pos (show (univ.image (B.sums a α)).card = k ∧ ∀ x ∈ univ.image (B.sums a α), 0 < x from ⟨hcard, hpos⟩)] at this
    exact this

end TuriMath.MillikenTaylor
