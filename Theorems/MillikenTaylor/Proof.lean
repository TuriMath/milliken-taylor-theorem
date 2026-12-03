import Mathlib
import Theorems.MillikenTaylor.A
import Theorems.MillikenTaylor.B
import Theorems.MillikenTaylor.Equiv

/-!
# Milliken–Taylor theorem: proof (Euler)

Ultrafilter proof in the style of Hindman–Strauss.  Fix an idempotent ultrafilter `p` on `ℕ`
consisting of positive integers.  For a predicate `C` on lists (the reversed list of block sums
`[x_k, …, x_1]`) we say `L p n C l` ("`C` is `n`-large above `l`") if
`∀ᶠ x₁ in p, … ∀ᶠ xₙ in p, C [xₙ, …, x₁] ++ l`.  Large sets are closed under finite
intersection and an ultrafilter dichotomy holds, so one colour class is `k`-large.
Then a sequence `a` is built so that all block-sum lists lie in `C`, maintaining for every
chain `α_j < … < α_1` (listed last block first) a `Valid` invariant (a "starred" membership in
the iterated `p`-large sets, as in Hindman's `A⋆` argument).
-/

namespace TuriMath.MillikenTaylor.P

open Filter Finset

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

section Large

variable (p : Ultrafilter ℕ)

/-- `L p n C l`: `C` is `n`-large above the (reversed) prefix `l`. -/
def L : ℕ → (List ℕ → Prop) → List ℕ → Prop
  | 0, C, l => C l
  | n + 1, C, l => ∀ᶠ x in p, L n C (x :: l)

variable {p}

lemma L_mono {C D : List ℕ → Prop} (h : ∀ l, C l → D l) :
    ∀ n l, L p n C l → L p n D l := by
  intro n
  induction n with
  | zero => intro l; exact h l
  | succ n ih => intro l hl; exact hl.mono fun x hx => ih _ hx

lemma L_and {C D : List ℕ → Prop} :
    ∀ n l, L p n C l → L p n D l → L p n (fun l => C l ∧ D l) l := by
  intro n
  induction n with
  | zero => intro l h1 h2; exact ⟨h1, h2⟩
  | succ n ih => intro l h1 h2; exact (h1.and h2).mono fun x hx => ih _ hx.1 hx.2

lemma L_false : ∀ n l, ¬ L p n (fun _ => False) l := by
  intro n
  induction n with
  | zero => intro l h; exact h
  | succ n ih => intro l h; obtain ⟨x, hx⟩ := h.exists; exact ih _ hx

lemma L_not {C : List ℕ → Prop} : ∀ n l, L p n C l ∨ L p n (fun l => ¬ C l) l := by
  intro n
  induction n with
  | zero => intro l; by_cases h : C l
            · exact Or.inl h
            · exact Or.inr h
  | succ n ih =>
    intro l
    by_cases h : ∀ᶠ x in p, L p n C (x :: l)
    · exact Or.inl h
    · right
      exact (Ultrafilter.eventually_not.2 h).mono fun x hx => (ih _).resolve_left hx

lemma L_forall {ι : Type*} [Finite ι] {C : ι → List ℕ → Prop} :
    ∀ n l, (∀ i, L p n (C i) l) → L p n (fun l => ∀ i, C i l) l := by
  intro n
  induction n with
  | zero => intro l h; exact h
  | succ n ih =>
    intro l h
    exact (Filter.eventually_all.2 h).mono fun x hx => ih _ hx

lemma L_colour {r : ℕ} (f : List ℕ → Fin r) (n : ℕ) (l : List ℕ) :
    ∃ i, L p n (fun l => f l = i) l := by
  by_contra h
  push_neg at h
  have h1 : ∀ i, L p n (fun l => ¬ f l = i) l := fun i => by
    rcases L_not (p := p) (C := fun l => f l = i) n l with h1 | h1
    · exact absurd h1 (h i)
    · exact h1
  have h2 := L_forall (p := p) (C := fun (i : Fin r) l => ¬ f l = i) n l h1
  exact L_false (p := p) n l (L_mono (fun l hl => hl (f l) rfl) n l h2)

end Large


/-- The two properties of the ultrafilter we use. -/
structure Idem (p : Ultrafilter ℕ) : Prop where
  add : ∀ s : ℕ → Prop, (∀ᶠ x in (p : Filter ℕ), s x) → ∀ᶠ x in (p : Filter ℕ), ∀ᶠ y in (p : Filter ℕ), s (x + y)
  gt : ∀ n, ∀ᶠ x in (p : Filter ℕ), n < x

section Valid

variable (p : Ultrafilter ℕ) (k : ℕ) (C : List ℕ → Prop)

/-- `E n l`: the `x` such that `C` is `n`-large above `x :: l`. -/
def E (n : ℕ) (l : List ℕ) : Set ℕ := {x | L p n C (x :: l)}

/-- The "starred" version `E⋆ = {x ∈ E | -x + E ∈ p}`. -/
def Es (n : ℕ) (l : List ℕ) : Set ℕ := {x | x ∈ E p C n l ∧ ∀ᶠ y in p, x + y ∈ E p C n l}

/-- The invariant on the reversed list of block sums `[t, s_{j-1}, …, s_1]`. -/
def Valid : List ℕ → Prop
  | [] => True
  | t :: l => l.length < k ∧ L p (k - l.length) C l ∧ t ∈ Es p C (k - l.length - 1) l

variable {p k C}

lemma Es_mem (hI : Idem p) {n : ℕ} {l : List ℕ} (h : ∀ᶠ x in p, x ∈ E p C n l) :
    ∀ᶠ x in p, x ∈ Es p C n l :=
  (h.and (hI.add _ h)).mono fun _ hx => hx

lemma Es_shift (hI : Idem p) {n : ℕ} {l : List ℕ} {x : ℕ} (hx : x ∈ Es p C n l) :
    ∀ᶠ y in p, x + y ∈ Es p C n l := by
  have hF : ∀ᶠ w in p, x + w ∈ E p C n l := hx.2
  have h2 := hI.add _ hF
  filter_upwards [hx.2, h2] with y hy hz
  exact ⟨hy, by simpa [add_assoc] using hz⟩

lemma valid_add (hI : Idem p) {t : ℕ} {l : List ℕ} (h : Valid p k C (t :: l)) :
    ∀ᶠ y in p, Valid p k C ((t + y) :: l) := by
  obtain ⟨h1, h2, h3⟩ := h
  filter_upwards [Es_shift hI h3] with y hy
  exact ⟨h1, h2, hy⟩

lemma valid_cons (hI : Idem p) {t : ℕ} {l : List ℕ} (h : Valid p k C (t :: l))
    (hlen : (t :: l).length < k) : ∀ᶠ y in p, Valid p k C (y :: t :: l) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlen' : l.length + 1 < k := by simpa using hlen
  obtain ⟨N, hN⟩ : ∃ N, k - l.length - 1 = N + 1 := ⟨k - l.length - 2, by omega⟩
  have e1 : k - (t :: l).length = N + 1 := by simp; omega
  have e2 : k - (t :: l).length - 1 = N := by simp; omega
  have h4 : L p (N + 1) C (t :: l) := by
    have := h3.1
    unfold E at this
    rw [hN] at this
    exact this
  have h5 : ∀ᶠ y in p, y ∈ E p C N (t :: l) := h4
  filter_upwards [Es_mem hI h5] with y hy
  refine ⟨hlen, ?_, ?_⟩
  · rw [e1]; exact h4
  · rw [e2]; exact hy

lemma valid_single (hI : Idem p) (hk : 0 < k) (hL : L p k C []) :
    ∀ᶠ y in p, Valid p k C [y] := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M + 1 := ⟨k - 1, by omega⟩
  have h5 : ∀ᶠ y in p, y ∈ E p C M [] := hL
  filter_upwards [Es_mem hI h5] with y hy
  exact ⟨by simp, by simpa using hL, by simpa using hy⟩

end Valid


section Good

variable (p : Ultrafilter ℕ) (k : ℕ) (C : List ℕ → Prop)

/-- A chain of blocks, listed last block first: nonempty, and every block is entirely below
the blocks listed before it. -/
def RChain (ℓ : List (Finset ℕ)) : Prop :=
  (∀ α ∈ ℓ, α.Nonempty) ∧ List.Pairwise (fun α β => ∀ x ∈ β, ∀ y ∈ α, x < y) ℓ

/-- The reversed list of block sums. -/
def sums (a : ℕ → ℕ) (ℓ : List (Finset ℕ)) : List ℕ := ℓ.map fun α => ∑ t ∈ α, a t

/-- `a` is good up to `m`: every chain of at most `k` blocks inside `range m` is valid. -/
def Good (a : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ ℓ : List (Finset ℕ), RChain ℓ → (∀ α ∈ ℓ, α ⊆ range m) → ℓ.length ≤ k →
    Valid p k C (sums a ℓ)

variable {p k C}

lemma finite_chains (m k : ℕ) :
    {ℓ : List (Finset ℕ) | ℓ.length ≤ k ∧ ∀ α ∈ ℓ, α ⊆ range m}.Finite := by
  have := List.finite_length_le (↥(((range m).powerset : Finset (Finset ℕ)) : Set (Finset ℕ))) k
  refine (this.image (List.map Subtype.val)).subset ?_
  rintro ℓ ⟨h1, h2⟩
  have hmem : ∀ α ∈ ℓ, α ∈ (((range m).powerset : Finset (Finset ℕ)) : Set (Finset ℕ)) :=
    fun α hα => Finset.mem_coe.2 (Finset.mem_powerset.2 (h2 α hα))
  refine ⟨ℓ.pmap (fun α h => (⟨α, h⟩ : ↥(((range m).powerset : Finset (Finset ℕ)) :
    Set (Finset ℕ)))) hmem, by simpa using h1, ?_⟩
  simp [List.map_pmap]

lemma sums_update {a : ℕ → ℕ} {m y : ℕ} {ℓ : List (Finset ℕ)}
    (h : ∀ α ∈ ℓ, α ⊆ range m) : sums (Function.update a m y) ℓ = sums a ℓ := by
  unfold sums
  refine List.map_congr_left fun α hα => Finset.sum_congr rfl fun t ht => ?_
  exact Function.update_of_ne (Nat.ne_of_lt (mem_range.1 (h α hα ht))) _ _

lemma step (hI : Idem p) (hk : 0 < k) (hL : L p k C []) (a : ℕ → ℕ) (m : ℕ)
    (hg : Good p k C a m) :
    ∀ᶠ y in p, 0 < y ∧ Good p k C (Function.update a m y) (m + 1) := by
  have hfin := finite_chains m k
  have hev : ∀ᶠ y in (p : Filter ℕ), ∀ ℓ ∈ {ℓ : List (Finset ℕ) | ℓ.length ≤ k ∧
      ∀ α ∈ ℓ, α ⊆ range m},
      RChain ℓ → ((ℓ.length < k → Valid p k C (y :: sums a ℓ)) ∧
        (∀ α ℓ', ℓ = α :: ℓ' → Valid p k C ((∑ t ∈ α, a t + y) :: sums a ℓ'))) := by
    rw [Filter.eventually_all_finite hfin]
    rintro ℓ ⟨hlen, hsub⟩
    have hv : RChain ℓ → Valid p k C (sums a ℓ) := fun hc => hg ℓ hc hsub hlen
    cases ℓ with
    | nil =>
      filter_upwards [valid_single hI hk hL] with y hy _
      exact ⟨fun _ => hy, by simp⟩
    | cons α ℓ' =>
      by_cases hc : RChain (α :: ℓ')
      · have hv' : Valid p k C ((∑ t ∈ α, a t) :: sums a ℓ') := hv hc
        have h1 := valid_add hI hv'
        have h2 : ∀ᶠ y in (p : Filter ℕ), ((α :: ℓ').length < k →
            Valid p k C (y :: sums a (α :: ℓ'))) := by
          by_cases hl : (α :: ℓ').length < k
          · exact (valid_cons hI hv' (by simpa [sums] using hl)).mono fun y hy _ => hy
          · exact Filter.Eventually.of_forall fun y h => absurd h hl
        filter_upwards [h1, h2] with y hy1 hy2 _
        refine ⟨hy2, ?_⟩
        intro β ℓ'' h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact hy1
      · exact Filter.Eventually.of_forall fun y h => absurd h hc
  filter_upwards [hev, hI.gt 0] with y hy hy0
  refine ⟨hy0, ?_⟩
  intro ℓ hch hsub hlen
  have hsumsub : ∀ ℓ : List (Finset ℕ), (∀ α ∈ ℓ, α ⊆ range m) →
      Valid p k C (sums a ℓ) → Valid p k C (sums (Function.update a m y) ℓ) := by
    intro ℓ hl hv; rw [sums_update hl]; exact hv
  cases ℓ with
  | nil => trivial
  | cons α ℓ' =>
    obtain ⟨hne, hpw⟩ := hch
    rw [List.pairwise_cons] at hpw
    have hαne : α.Nonempty := hne α (by simp)
    by_cases hα : α ⊆ range m
    · have hall : ∀ β ∈ α :: ℓ', β ⊆ range m := by
        intro β hβ
        rcases List.mem_cons.1 hβ with rfl | hβ'
        · exact hα
        · intro x hx
          obtain ⟨z, hz⟩ := hαne
          have := hpw.1 β hβ' x hx z hz
          exact mem_range.2 (lt_trans this (mem_range.1 (hα hz)))
      rw [sums_update hall]
      exact hg _ ⟨hne, List.pairwise_cons.2 hpw⟩ hall hlen
    · obtain ⟨z, hzα, hzm⟩ := Finset.not_subset.1 hα
      have hz1 : z < m + 1 := mem_range.1 (hsub α (by simp) hzα)
      have hzeq : z = m := by
        have : ¬ z < m := fun h => hzm (mem_range.2 h)
        omega
      subst hzeq
      have hℓ'sub : ∀ β ∈ ℓ', β ⊆ range z := by
        intro β hβ x hx
        exact mem_range.2 (hpw.1 β hβ x hx z hzα)
      have hβsub : α.erase z ⊆ range z := by
        intro x hx
        rw [mem_erase] at hx
        have := mem_range.1 (hsub α (by simp) hx.2)
        exact mem_range.2 (by omega)
      have hsum : ∑ t ∈ α, Function.update a z y t = y + ∑ t ∈ α.erase z, a t := by
        rw [← Finset.add_sum_erase α _ hzα, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        exact Function.update_of_ne (Nat.ne_of_lt (mem_range.1 (hβsub ht))) _ _
      have hrc' : RChain ℓ' := ⟨fun β hβ => hne β (by simp [hβ]), hpw.2⟩
      have hs' : sums (Function.update a z y) (α :: ℓ') =
          (y + ∑ t ∈ α.erase z, a t) :: sums a ℓ' := by
        have := sums_update (a := a) (m := z) (y := y) hℓ'sub
        simp only [sums, List.map_cons, hsum] at this ⊢
        rw [this]
      rw [hs']
      by_cases hβ : (α.erase z).Nonempty
      · have hrc : RChain ((α.erase z) :: ℓ') := by
          refine ⟨?_, ?_⟩
          · intro β hβ'
            rcases List.mem_cons.1 hβ' with rfl | h
            · exact hβ
            · exact hne β (by simp [h])
          · refine List.pairwise_cons.2 ⟨?_, hpw.2⟩
            intro β hβ' x hx w hw
            exact hpw.1 β hβ' x hx w (mem_of_mem_erase hw)
        have hmem : (α.erase z :: ℓ') ∈ {ℓ : List (Finset ℕ) | ℓ.length ≤ k ∧
            ∀ α ∈ ℓ, α ⊆ range z} := by
          refine ⟨by simpa using hlen, ?_⟩
          intro β hβ'
          rcases List.mem_cons.1 hβ' with rfl | h
          · exact hβsub
          · exact hℓ'sub β h
        have := (hy _ hmem hrc).2 (α.erase z) ℓ' rfl
        rw [add_comm]; exact this
      · have hempty : α.erase z = ∅ := Finset.not_nonempty_iff_eq_empty.1 hβ
        rw [hempty]
        simp only [Finset.sum_empty, add_zero]
        have hmem : ℓ' ∈ {ℓ : List (Finset ℕ) | ℓ.length ≤ k ∧ ∀ α ∈ ℓ, α ⊆ range z} :=
          ⟨by simp at hlen; omega, hℓ'sub⟩
        exact (hy _ hmem hrc').1 (by simp at hlen; omega)

end Good


section Seq

variable {p : Ultrafilter ℕ} {k : ℕ} {C : List ℕ → Prop}

lemma good_congr {a b : ℕ → ℕ} {m : ℕ} (h : ∀ i < m, a i = b i) (hg : Good p k C a m) :
    Good p k C b m := by
  intro ℓ hch hsub hlen
  have : sums b ℓ = sums a ℓ := by
    unfold sums
    refine List.map_congr_left fun α hα => Finset.sum_congr rfl fun t ht => ?_
    exact (h t (mem_range.1 (hsub α hα ht))).symm
  rw [this]; exact hg ℓ hch hsub hlen

lemma good_zero (a : ℕ → ℕ) : Good p k C a 0 := by
  intro ℓ hch hsub hlen
  cases ℓ with
  | nil => trivial
  | cons α ℓ' =>
    obtain ⟨t, ht⟩ := hch.1 α (by simp)
    simpa using hsub α (by simp) ht

lemma step_exists (hI : Idem p) (hk : 0 < k) (hL : L p k C []) (a : ℕ → ℕ) (m : ℕ)
    (hg : Good p k C a m) : ∃ y, 0 < y ∧ Good p k C (Function.update a m y) (m + 1) :=
  (step hI hk hL a m hg).exists

open Classical in
/-- The next value in the construction. -/
noncomputable def nextVal (hI : Idem p) (hk : 0 < k) (hL : L p k C []) (a : ℕ → ℕ) (m : ℕ) : ℕ :=
  if h : Good p k C a m then Classical.choose (step_exists hI hk hL a m h) else 1

/-- The sequence of approximations. -/
noncomputable def seqA (hI : Idem p) (hk : 0 < k) (hL : L p k C []) : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | m + 1 => Function.update (seqA hI hk hL m) m (nextVal hI hk hL (seqA hI hk hL m) m)

lemma seqA_good (hI : Idem p) (hk : 0 < k) (hL : L p k C []) :
    ∀ m, Good p k C (seqA hI hk hL m) m ∧ ∀ i < m, 0 < seqA hI hk hL m i := by
  intro m
  induction m with
  | zero => exact ⟨good_zero _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨hg, hpos⟩ := ih
    have h := Classical.choose_spec (step_exists hI hk hL (seqA hI hk hL m) m hg)
    have hnv : nextVal hI hk hL (seqA hI hk hL m) m =
        Classical.choose (step_exists hI hk hL (seqA hI hk hL m) m hg) := dif_pos hg
    refine ⟨?_, ?_⟩
    · show Good p k C (Function.update (seqA hI hk hL m) m _) (m + 1)
      rw [hnv]; exact h.2
    · intro i hi
      show 0 < Function.update (seqA hI hk hL m) m _ i
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne (Nat.ne_of_lt hi)]; exact hpos i hi
      · rw [Function.update_self, hnv]; exact h.1

lemma seqA_agree (hI : Idem p) (hk : 0 < k) (hL : L p k C []) (m : ℕ) :
    ∀ n, m ≤ n → ∀ i < m, seqA hI hk hL n i = seqA hI hk hL m i := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => intro i _; rfl
  | succ n hmn ih =>
    intro i hi
    show Function.update (seqA hI hk hL n) n _ i = _
    rw [Function.update_of_ne (by omega)]; exact ih i hi

lemma exists_seq (hI : Idem p) (hk : 0 < k) (hL : L p k C []) :
    ∃ a : ℕ → ℕ, (∀ n, 0 < a n) ∧ ∀ m, Good p k C a m := by
  refine ⟨fun i => seqA hI hk hL (i + 1) i, fun n => (seqA_good hI hk hL (n + 1)).2 n (by omega),
    fun m => ?_⟩
  refine good_congr (fun i hi => ?_) (seqA_good hI hk hL m).1
  exact (seqA_agree hI hk hL (i + 1) m (by omega) i (by omega)).symm ▸ rfl

end Seq


section Final

lemma FS_pos : ∀ {a : Stream' ℕ} {m : ℕ}, (∀ n, 0 < a n) → Hindman.FS a m → 0 < m := by
  intro a m ha h
  induction h with
  | head a => exact ha 0
  | of_tail a m _ ih => exact ih fun n => ha (n + 1)
  | cons a m _ ih => exact Nat.add_pos_left (ha 0) m

lemma exists_idem : ∃ p : Ultrafilter ℕ, Idem p := by
  obtain ⟨p, hp, hFS⟩ := Hindman.exists_idempotent_ultrafilter_le_FS (fun n : ℕ => n + 1)
  have hadd : ∀ s : ℕ → Prop, (∀ᶠ x in (p : Filter ℕ), s x) →
      ∀ᶠ x in (p : Filter ℕ), ∀ᶠ y in (p : Filter ℕ), s (x + y) := by
    intro s hs
    have : ∀ᶠ m in ((p + p : Ultrafilter ℕ) : Filter ℕ), s m := by rw [hp]; exact hs
    exact (Ultrafilter.eventually_add p p s).1 this
  have hpos : ∀ᶠ x in (p : Filter ℕ), 0 < x :=
    hFS.mono fun x hx => FS_pos (fun n => Nat.succ_pos n) hx
  refine ⟨p, hadd, ?_⟩
  intro n
  induction n with
  | zero => exact hpos
  | succ n ih =>
    by_cases h : ∀ᶠ x in (p : Filter ℕ), x = n + 1
    · exfalso
      have h2 := hadd _ h
      obtain ⟨x, hx1, hx2⟩ := (h.and h2).exists
      obtain ⟨y, hy1, hy2⟩ := (hx2.and hpos).exists
      omega
    · filter_upwards [ih, Ultrafilter.eventually_not.2 h] with x h1 h2
      omega

lemma L_struct {p : Ultrafilter ℕ} (hI : Idem p) : ∀ n (l : List ℕ), List.Pairwise (· > ·) l →
    L p n (fun l' => l'.length = n + l.length ∧ List.Pairwise (· > ·) l') l := by
  intro n
  induction n with
  | zero => intro l hl; exact ⟨by simp, hl⟩
  | succ n ih =>
    intro l hl
    filter_upwards [hI.gt l.sum] with x hx
    have hx' : List.Pairwise (· > ·) (x :: l) := by
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, hl⟩
      exact lt_of_le_of_lt (List.le_sum_of_mem hy) hx
    refine L_mono (fun l' h => ?_) n _ (ih (x :: l) hx')
    refine ⟨?_, h.2⟩
    have := h.1
    simp at this ⊢
    omega

theorem mainB : B.Statement := by
  intro k hk r c
  obtain ⟨p, hI⟩ := exists_idem
  obtain ⟨i, hi⟩ := L_colour (p := p) (fun l => c l.toFinset) k []
  have hs := L_struct hI k [] List.Pairwise.nil
  set C : List ℕ → Prop := fun l => (c l.toFinset = i) ∧
    (l.length = k + [].length ∧ List.Pairwise (· > ·) l) with hC
  have hL : L p k C [] := L_and k [] hi hs
  obtain ⟨a, ha, hgood⟩ := exists_seq hI hk hL
  refine ⟨i, a, ha, fun α hα => ?_⟩
  obtain ⟨m, hm⟩ := Finset.exists_nat_subset_range (Finset.univ.biUnion α)
  set ℓ : List (Finset ℕ) := (List.ofFn α).reverse with hℓ
  have hch : RChain ℓ := by
    refine ⟨fun β hβ => ?_, ?_⟩
    · rw [hℓ, List.mem_reverse, List.mem_ofFn] at hβ
      obtain ⟨j, rfl⟩ := hβ
      exact hα.1 j
    · rw [hℓ, List.pairwise_reverse, List.pairwise_ofFn]
      intro j1 j2 hj x hx y hy
      exact hα.2 j1 j2 hj x hx y hy
  have hsub : ∀ β ∈ ℓ, β ⊆ range m := by
    intro β hβ
    rw [hℓ, List.mem_reverse, List.mem_ofFn] at hβ
    obtain ⟨j, rfl⟩ := hβ
    exact fun x hx => hm (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩)
  have hlen : ℓ.length = k := by simp [hℓ]
  have hv := hgood m ℓ hch hsub hlen.le
  have hsums : sums a ℓ = (List.ofFn (B.sums a α)).reverse := by
    simp only [sums, hℓ, List.map_reverse, List.map_ofFn]
    rfl
  rw [hsums] at hv
  obtain ⟨t, l, htl⟩ : ∃ t l, (List.ofFn (B.sums a α)).reverse = t :: l := by
    cases h : (List.ofFn (B.sums a α)).reverse with
    | nil => simp at h; omega
    | cons t l => exact ⟨t, l, rfl⟩
  have hl : l.length = k - 1 := by
    have := congrArg List.length htl
    simp at this; omega
  rw [htl] at hv
  obtain ⟨-, -, hmem⟩ := hv
  have hk1 : k - l.length - 1 = 0 := by omega
  rw [hk1] at hmem
  have hC' : C (t :: l) := hmem.1
  have hC'' := hC'
  simp only [hC] at hC''
  obtain ⟨hcol, hlenk, hpw⟩ := hC''
  rw [← htl] at hpw hcol
  have hnd : (List.ofFn (B.sums a α)).Nodup := by
    have h1 : (List.ofFn (B.sums a α)).reverse.Nodup := hpw.imp (fun h => ne_of_gt h)
    exact List.nodup_reverse.1 h1
  refine ⟨List.nodup_ofFn.1 hnd, ?_⟩
  have himg : Finset.univ.image (B.sums a α) = (List.ofFn (B.sums a α)).toFinset := by
    ext x; simp
  rw [himg, ← List.toFinset_reverse]
  exact hcol

end Final

end TuriMath.MillikenTaylor.P

namespace TuriMath.MillikenTaylor

/-- **Milliken–Taylor theorem** (statement A). -/
theorem main : A.Statement := equiv.mpr P.mainB

end TuriMath.MillikenTaylor
