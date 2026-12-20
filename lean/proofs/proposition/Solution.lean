import Target
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

open EggeFishburnTenFourteen

/-! Stage 1: Pell arithmetic, occurs characterization, and involution symmetries -/

def pellQ (n : ℕ) : ℕ :=
  (pell n + pell (n - 1) + 1) / 2

def pellSeq : ℕ → ℕ
  | 0 => 1
  | n + 1 => pellQ (n + 1)

def bCount : ℕ → ℕ
  | 0 => 1
  | m + 1 => 2 ^ m

def indecCount : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => 2 ^ n

lemma pell_add_prev_odd (n : ℕ) : (pell (n + 1) + pell n) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [pell] at ih ⊢
    omega

lemma pellSeq_zero : pellSeq 0 = 1 := by decide
lemma pellSeq_one : pellSeq 1 = 1 := by decide
lemma pellSeq_two : pellSeq 2 = 2 := by decide
lemma pellSeq_three : pellSeq 3 = 4 := by decide

lemma pellSeq_rec (n : ℕ) : pellSeq (n + 2) = 2 * pellSeq (n + 1) + pellSeq n - 1 := by
  cases n with
  | zero => decide
  | succ m =>
    have h0 : (pell (m + 1) + pell m) % 2 = 1 := pell_add_prev_odd m
    have h1 : (pell (m + 2) + pell (m + 1)) % 2 = 1 := pell_add_prev_odd (m + 1)
    have h2 : (pell (m + 3) + pell (m + 2)) % 2 = 1 := pell_add_prev_odd (m + 2)
    have hp1 : pell (m + 3) = 2 * pell (m + 2) + pell (m + 1) := rfl
    have hp2 : pell (m + 2) = 2 * pell (m + 1) + pell m := rfl
    have hq0 : pellSeq (m + 1) = (pell (m + 1) + pell m + 1) / 2 := rfl
    have hq1 : pellSeq (m + 2) = (pell (m + 2) + pell (m + 1) + 1) / 2 := rfl
    have hq2 : pellSeq (m + 3) = (pell (m + 3) + pell (m + 2) + 1) / 2 := rfl
    change pellSeq (m + 3) = 2 * pellSeq (m + 2) + pellSeq (m + 1) - 1
    omega

lemma pellSeq_pos (n : ℕ) : 1 ≤ pellSeq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      rw [pellSeq_rec]
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      omega

lemma pellSeq_sum_rec (n : ℕ) :
    pellSeq (n + 1) =
      ∑ k ∈ Finset.range (n + 1), indecCount (k + 1) * pellSeq (n - k) := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have hsplit :
          ∑ k ∈ Finset.range (m + 3), indecCount (k + 1) * pellSeq (m + 2 - k) =
          pellSeq (m + 2) + pellSeq (m + 1) +
          ∑ k ∈ Finset.range (m + 1), indecCount (k + 3) * pellSeq (m - k) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hc1 : indecCount 1 = 1 := rfl
        have hc2 : indecCount 2 = 1 := rfl
        have hsub1 : m + 2 - 0 = m + 2 := rfl
        have hsub2 : m + 2 - 1 = m + 1 := rfl
        have hsub3 : ∀ k, m + 2 - (k + 1 + 1) = m - k := fun k => by omega
        simp only [hc1, hc2, one_mul, hsub1, hsub2, hsub3]
        ring
      have hsplit_prev :
          ∑ k ∈ Finset.range (m + 2), indecCount (k + 1) * pellSeq (m + 1 - k) =
          pellSeq (m + 1) +
          ∑ k ∈ Finset.range (m + 1), indecCount (k + 2) * pellSeq (m - k) := by
        rw [Finset.sum_range_succ']
        have hc1 : indecCount 1 = 1 := rfl
        have hsub1 : m + 1 - 0 = m + 1 := rfl
        have hsub2 : ∀ k, m + 1 - (k + 1) = m - k := fun k => by omega
        simp only [hc1, one_mul, hsub1, hsub2]
        ring
      have hpow :
          ∑ k ∈ Finset.range (m + 1), indecCount (k + 3) * pellSeq (m - k) + pellSeq m =
          2 * (∑ k ∈ Finset.range (m + 1), indecCount (k + 2) * pellSeq (m - k)) := by
        cases m with
        | zero =>
          simp [indecCount, pellSeq_zero]
        | succ r =>
          rw [Finset.sum_range_succ' (f := fun k => indecCount (k + 3) * pellSeq (r + 1 - k))]
          rw [Finset.sum_range_succ' (f := fun k => indecCount (k + 2) * pellSeq (r + 1 - k))]
          have hrest :
              ∑ x ∈ Finset.range (r + 1), indecCount (x + 1 + 3) * pellSeq (r + 1 - (x + 1)) =
              2 * ∑ x ∈ Finset.range (r + 1), indecCount (x + 1 + 2) * pellSeq (r + 1 - (x + 1)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            have h1 : indecCount (x + 1 + 3) = 2 ^ (x + 1) := rfl
            have h2 : indecCount (x + 1 + 2) = 2 ^ x := rfl
            rw [h1, h2]
            ring
          have h0a : indecCount (0 + 3) = 1 := rfl
          have h0b : indecCount (0 + 2) = 1 := rfl
          rw [hrest, h0a, h0b]
          simp only [Nat.sub_zero, one_mul]
          ring
      change pellSeq (m + 3) = ∑ k ∈ Finset.range (m + 3), indecCount (k + 1) * pellSeq (m + 2 - k)
      rw [hsplit]
      change pellSeq (m + 2) = ∑ k ∈ Finset.range (m + 2), indecCount (k + 1) * pellSeq (m + 1 - k) at ih
      rw [hsplit_prev] at ih
      have hr1 : pellSeq (m + 3) = 2 * pellSeq (m + 2) + pellSeq (m + 1) - 1 := pellSeq_rec (m + 1)
      have hr0 : pellSeq (m + 2) = 2 * pellSeq (m + 1) + pellSeq m - 1 := pellSeq_rec m
      have hp1 := pellSeq_pos m
      have hp2 := pellSeq_pos (m + 1)
      omega

lemma pellSeq_block_rec (n : ℕ) :
    pellSeq (n + 1) = pellSeq n + ∑ m ∈ Finset.range n, bCount m * pellSeq (n - 1 - m) := by
  rw [pellSeq_sum_rec n, Finset.sum_range_succ']
  have hc1 : indecCount 1 = 1 := rfl
  rw [hc1, one_mul, Nat.sub_zero, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  cases m with
  | zero =>
    simp [indecCount, bCount]
  | succ r =>
    have hsub : n - (r + 1 + 1) = n - 1 - (r + 1) := by omega
    rw [hsub]
    rfl

/-! numnumnum Index-based characterization of occurs -/

lemma foldr_max_perm_range (pat : List ℕ) (k : ℕ) (hperm : pat.Perm (List.range' 1 k)) :
    pat.foldr max 0 = k := by
  have hmem : ∀ x ∈ pat, x ≤ k := by
    intro x hx
    have := hperm.subset hx
    rw [List.mem_range'] at this
    omega
  have hle : pat.foldr max 0 ≤ k := by
    clear hperm
    induction pat with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, max_le_iff]
      exact ⟨hmem a (by simp), ih (fun x hx => hmem x (by simp [hx]))⟩
  cases k with
  | zero => omega
  | succ m =>
    have hge : m + 1 ≤ pat.foldr max 0 := by
      have hin : m + 1 ∈ pat := hperm.symm.subset (by rw [List.mem_range']; exact ⟨m, by omega, by omega⟩)
      clear hperm hmem hle
      induction pat with
      | nil => simp at hin
      | cons a l ih =>
        simp only [List.foldr_cons, le_max_iff]
        rcases List.mem_cons.mp hin with rfl | hl
        · exact Or.inl le_rfl
        · exact Or.inr (ih hl)
    omega

lemma sublist_iff_exists_strictMono {α : Type*} (l₁ l₂ : List α) :
    l₁.Sublist l₂ ↔ ∃ f : Fin l₁.length → Fin l₂.length,
      StrictMono f ∧ ∀ i, l₂[f i] = l₁[i] := by
  constructor
  · intro h
    induction h with
    | slnil => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | cons a _ ih =>
      rcases ih with ⟨f, hmono, hget⟩
      refine ⟨fun i => (f i).succ, fun i j hij => Fin.succ_lt_succ_iff.mpr (hmono hij), fun i => ?_⟩
      simpa using hget i
    | cons_cons a _ ih =>
      rcases ih with ⟨f, hmono, hget⟩
      let g : Fin (_ + 1) → Fin (_ + 1) := Fin.cases ⟨0, Nat.zero_lt_succ _⟩ (fun i => (f i).succ)
      refine ⟨g, ?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl _)
          | succ j' =>
            show (⟨0, Nat.zero_lt_succ _⟩ : Fin _) < (f j').succ
            exact Nat.zero_lt_succ _
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' =>
            show (f i').succ < (f j').succ
            exact Fin.succ_lt_succ_iff.mpr (hmono (Fin.succ_lt_succ_iff.mp hij))
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i' => simpa [g] using hget i'
  · rintro ⟨f, hmono, hget⟩
    induction l₂ generalizing l₁ with
    | nil =>
      cases l₁ with
      | nil => exact List.Sublist.slnil
      | cons a t => exact (Fin.elim0 (f ⟨0, by simp⟩))
    | cons b l₂ ih =>
      cases l₁ with
      | nil => exact List.nil_sublist _
      | cons a t =>
        by_cases h0 : (f ⟨0, by simp⟩).val = 0
        · have hab : b = a := by
            have hf0 : f ⟨0, by simp⟩ = ⟨0, by simp⟩ := Fin.ext h0
            have h := hget ⟨0, by simp⟩
            have h' : (b :: l₂)[f ⟨0, by simp⟩] = (b :: l₂)[(⟨0, by simp⟩ : Fin (b :: l₂).length)] :=
              congrArg (fun x : Fin (b :: l₂).length => (b :: l₂)[x]) hf0
            exact h'.symm.trans h
          subst hab
          apply List.Sublist.cons_cons
          have hpos : ∀ i : Fin t.length, 0 < (f i.succ).val := by
            intro i
            have hlt : f ⟨0, by simp⟩ < f i.succ := hmono (show (⟨0, by simp⟩ : Fin (b :: t).length) < i.succ from Nat.zero_lt_succ i.val)
            omega
          let f' : Fin t.length → Fin l₂.length := fun i =>
            ⟨(f i.succ).val - 1, by have h1 := (f i.succ).isLt; have h2 := hpos i; simp at h1; omega⟩
          apply ih t f'
          · intro i j hij
            have hlt := hmono (show i.succ < j.succ from Nat.succ_lt_succ hij)
            have h2 := hpos i
            show (f i.succ).val - 1 < (f j.succ).val - 1
            omega
          · intro i
            have h2 := hpos i
            have hget_i : (b :: l₂)[(f i.succ).val] = t[i.val] := hget i.succ
            have hlt_l2 : (f i.succ).val - 1 < l₂.length := by have := (f i.succ).isLt; simp at this; omega
            have hidx : (b :: l₂)[(f i.succ).val] = l₂[(f i.succ).val - 1]'hlt_l2 := by
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (f i.succ).val ≠ 0)
              simp [hm]
            exact hidx.symm.trans hget_i
        · apply List.Sublist.cons
          have hpos : ∀ i : Fin (a :: t).length, 0 < (f i).val := by
            intro i
            by_cases hi : i.val = 0
            · have : i = ⟨0, by simp⟩ := Fin.ext hi
              rw [this]; omega
            · have h0i := hmono (show (⟨0, by simp⟩ : Fin (a :: t).length) < i from Nat.pos_of_ne_zero hi)
              omega
          let f' : Fin (a :: t).length → Fin l₂.length := fun i =>
            ⟨(f i).val - 1, by have h1 := (f i).isLt; have h2 := hpos i; simp at h1; omega⟩
          apply ih (a :: t) f'
          · intro i j hij
            have hlt := hmono hij
            have h2 := hpos i
            show (f i).val - 1 < (f j).val - 1
            omega
          · intro i
            have h2 := hpos i
            have hget_i : (b :: l₂)[(f i).val] = (a :: t)[i.val] := hget i
            have hlt_l2 : (f i).val - 1 < l₂.length := by have := (f i).isLt; simp at this; omega
            have hidx : (b :: l₂)[(f i).val] = l₂[(f i).val - 1]'hlt_l2 := by
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (f i).val ≠ 0)
              simp [hm]
            exact hidx.symm.trans hget_i

lemma occurs_iff_strictMono {pat word : List ℕ} {k : ℕ}
    (hperm : pat.Perm (List.range' 1 k)) :
    occurs pat word ↔
      ∃ f : Fin pat.length → Fin word.length,
        StrictMono f ∧
        ∀ i j : Fin pat.length, pat[i] < pat[j] → word[f i] < word[f j] := by
  unfold occurs
  rw [foldr_max_perm_range pat k hperm]
  have hnodup : pat.Nodup := hperm.nodup_iff.mpr (List.nodup_range')
  have hmem_range : ∀ i : Fin pat.length, 1 ≤ pat[i] ∧ pat[i] ≤ k := by
    intro i
    have h1 := hperm.subset (List.getElem_mem i.isLt)
    rcases List.mem_range'.mp h1 with ⟨j, hj, hjeq⟩
    change 1 ≤ pat[i.val] ∧ pat[i.val] ≤ k
    omega
  constructor
  · rintro ⟨vals, hinc, hmem, hsub⟩
    rw [sublist_iff_exists_strictMono] at hsub
    rcases hsub with ⟨f, hmono, hget⟩
    have hvals_strict : ∀ a b, 1 ≤ a → a < b → b ≤ k → vals a < vals b := by
      intro a b ha hab hb
      induction b with
      | zero => omega
      | succ m ih =>
        by_cases ham : a = m
        · subst ham; exact hinc a ha (by omega)
        · exact lt_trans (ih (by omega) (by omega)) (hinc m (by omega) (by omega))
    refine ⟨fun i => f ⟨i.val, by simp⟩, fun i j hij => hmono hij, fun i j hlt => ?_⟩
    have hi : word[f ⟨i.val, by simp⟩] = vals pat[i] := by
      have := hget ⟨i.val, by simp⟩
      simpa using this
    have hj : word[f ⟨j.val, by simp⟩] = vals pat[j] := by
      have := hget ⟨j.val, by simp⟩
      simpa using this
    rw [hi, hj]
    exact hvals_strict pat[i] pat[j] (hmem_range i).1 hlt (hmem_range j).2
  · rintro ⟨f, hmono, hord⟩
    have hpos_of_rank : ∀ r, 1 ≤ r → r ≤ k → ∃ i : Fin pat.length, pat[i] = r := by
      intro r hr1 hrk
      have hin : r ∈ pat := hperm.symm.subset (by rw [List.mem_range']; exact ⟨r - 1, by omega, by omega⟩)
      rcases List.getElem_of_mem hin with ⟨idx, hidx, hval⟩
      exact ⟨⟨idx, hidx⟩, hval⟩
    classical
    let vals : ℕ → ℕ := fun r =>
      if h : 1 ≤ r ∧ r ≤ k then
        word[f (Classical.choose (hpos_of_rank r h.1 h.2))]
      else 0
    have hvals_eq : ∀ i : Fin pat.length, vals pat[i] = word[f i] := by
      intro i
      have hr := hmem_range i
      simp only [vals, hr, and_self, ↓reduceDIte]
      have hspec := Classical.choose_spec (hpos_of_rank pat[i] hr.1 hr.2)
      have heq : Classical.choose (hpos_of_rank pat[i] hr.1 hr.2) = i :=
        Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hspec)
      exact congrArg (fun x : Fin pat.length => word[f x]) heq
    refine ⟨vals, ?_, ?_, ?_⟩
    · intro r hr1 hrk
      rcases hpos_of_rank r hr1 (by omega) with ⟨i, hi⟩
      rcases hpos_of_rank (r + 1) (by omega) (by omega) with ⟨j, hj⟩
      have hr1' : vals r = word[f i] := by rw [← hi]; exact hvals_eq i
      have hr2' : vals (r + 1) = word[f j] := by rw [← hj]; exact hvals_eq j
      rw [hr1', hr2']
      exact hord i j (by omega)
    · intro r hr1 hrk
      rcases hpos_of_rank r hr1 hrk with ⟨i, hi⟩
      rw [← hi, hvals_eq i]
      exact List.getElem_mem (f i).isLt
    · rw [sublist_iff_exists_strictMono]
      refine ⟨fun i => f ⟨i.val, by simpa using i.isLt⟩, fun i j hij => hmono hij, fun i => ?_⟩
      let idx : Fin pat.length := ⟨i.val, by simpa using i.isLt⟩
      have h1 : (pat.map vals)[i] = vals pat[idx] := by simp [idx]
      rw [h1]
      exact (hvals_eq idx).symm

/-! numnumnum Reverse-complement and inverse symmetries for involutionAvoiders -/

def rcWord (n : ℕ) (w : List ℕ) : List ℕ :=
  w.reverse.map (fun x => n + 1 - x)

lemma rcWord_length (n : ℕ) (w : List ℕ) : (rcWord n w).length = w.length := by
  simp [rcWord]

lemma rcWord_getElem (n : ℕ) (w : List ℕ) (i : ℕ) (hi : i < (rcWord n w).length) :
    (rcWord n w)[i] = n + 1 - w[w.length - 1 - i]'(by rw [rcWord_length] at hi; omega) := by
  simp [rcWord, List.getElem_reverse]

lemma rcWord_perm {n : ℕ} {w : List ℕ} (hperm : w.Perm (List.range' 1 n)) :
    (rcWord n w).Perm (List.range' 1 n) := by
  have hrev : w.reverse.Perm (List.range' 1 n) := (List.reverse_perm w).trans hperm
  have hmap : (rcWord n w).Perm ((List.range' 1 n).map (fun x => n + 1 - x)) :=
    hrev.map _
  refine hmap.trans ?_
  have hrange : ((List.range' 1 n).map (fun x => n + 1 - x)) = (List.range' 1 n).reverse := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range', List.getElem_reverse, List.length_range',
                 List.length_map, List.length_reverse] at hi1 hi2 ⊢
      omega
  rw [hrange]
  exact List.reverse_perm _

lemma rcWord_involutive {n : ℕ} {w : List ℕ} (hmem : ∀ x ∈ w, 1 ≤ x ∧ x ≤ n) :
    rcWord n (rcWord n w) = w := by
  apply List.ext_getElem
  · simp [rcWord]
  · intro i hi1 hi2
    rw [rcWord_getElem, rcWord_getElem]
    simp only [rcWord_length]
    have hidx : w.length - 1 - (w.length - 1 - i) = i := by omega
    have hb := hmem w[i] (List.getElem_mem hi2)
    have hget : w[w.length - 1 - (w.length - 1 - i)]'(by omega) = w[i] := by simp [hidx]
    rw [hget]
    omega

lemma rcWord_occurs_iff {n k : ℕ} {w pat : List ℕ}
    (hw : ∀ x ∈ w, 1 ≤ x ∧ x ≤ n)
    (hpat : pat.Perm (List.range' 1 k)) :
    occurs (rcWord k pat) (rcWord n w) ↔ occurs pat w := by
  have hrcpat : (rcWord k pat).Perm (List.range' 1 k) := rcWord_perm hpat
  rw [occurs_iff_strictMono hrcpat, occurs_iff_strictMono hpat]
  have hlw : (rcWord n w).length = w.length := rcWord_length n w
  have hlp : (rcWord k pat).length = pat.length := rcWord_length k pat
  have hpat_mem : ∀ x ∈ pat, 1 ≤ x ∧ x ≤ k := by
    intro x hx
    have h1 := hpat.subset hx
    rcases List.mem_range'.mp h1 with ⟨_, _, _⟩
    omega
  constructor
  · rintro ⟨f, hmono, hord⟩
    let g : Fin pat.length → Fin w.length := fun i =>
      let i' : Fin (rcWord k pat).length := ⟨pat.length - 1 - i.val, by have := i.isLt; omega⟩
      ⟨w.length - 1 - (f i').val, by have := (f i').isLt; omega⟩
    refine ⟨g, ?_, ?_⟩
    · intro i j hij
      let i' : Fin (rcWord k pat).length := ⟨pat.length - 1 - i.val, by have := i.isLt; omega⟩
      let j' : Fin (rcWord k pat).length := ⟨pat.length - 1 - j.val, by have := j.isLt; omega⟩
      have hlt : j' < i' := by
        show pat.length - 1 - j.val < pat.length - 1 - i.val
        have := j.isLt; omega
      have hf := hmono hlt
      have hfj := (f j').isLt
      have hfi := (f i').isLt
      show w.length - 1 - (f i').val < w.length - 1 - (f j').val
      omega
    · intro i j hij
      let i' : Fin (rcWord k pat).length := ⟨pat.length - 1 - i.val, by have := i.isLt; omega⟩
      let j' : Fin (rcWord k pat).length := ⟨pat.length - 1 - j.val, by have := j.isLt; omega⟩
      have hpi : (rcWord k pat)[i'] = k + 1 - pat[i] := by
        have h1 := rcWord_getElem k pat i'.val i'.isLt
        have h2 : pat.length - 1 - i'.val = i.val := by have := i.isLt; simp only [i']; omega
        have h3 : pat[pat.length - 1 - i'.val]'(by omega) = pat[i] := by simp [h2]
        exact h1.trans (congrArg (fun x => k + 1 - x) h3)
      have hpj : (rcWord k pat)[j'] = k + 1 - pat[j] := by
        have h1 := rcWord_getElem k pat j'.val j'.isLt
        have h2 : pat.length - 1 - j'.val = j.val := by have := j.isLt; simp only [j']; omega
        have h3 : pat[pat.length - 1 - j'.val]'(by omega) = pat[j] := by simp [h2]
        exact h1.trans (congrArg (fun x => k + 1 - x) h3)
      have hbi := hpat_mem pat[i] (List.getElem_mem i.isLt)
      have hbj := hpat_mem pat[j] (List.getElem_mem j.isLt)
      have hji : (rcWord k pat)[j'] < (rcWord k pat)[i'] := by omega
      have hwf := hord j' i' hji
      have hw1 : (rcWord n w)[f j'] = n + 1 - w[g j] := rcWord_getElem n w (f j').val (f j').isLt
      have hw2 : (rcWord n w)[f i'] = n + 1 - w[g i] := rcWord_getElem n w (f i').val (f i').isLt
      have hwbi := hw w[g i] (List.getElem_mem (g i).isLt)
      have hwbj := hw w[g j] (List.getElem_mem (g j).isLt)
      omega
  · rintro ⟨f, hmono, hord⟩
    let g : Fin (rcWord k pat).length → Fin (rcWord n w).length := fun i =>
      let i' : Fin pat.length := ⟨pat.length - 1 - i.val, by have := i.isLt; omega⟩
      ⟨w.length - 1 - (f i').val, by have := (f i').isLt; omega⟩
    refine ⟨g, ?_, ?_⟩
    · intro i j hij
      let i' : Fin pat.length := ⟨pat.length - 1 - i.val, by have := i.isLt; omega⟩
      let j' : Fin pat.length := ⟨pat.length - 1 - j.val, by have := j.isLt; omega⟩
      have hlt : j' < i' := by
        show pat.length - 1 - j.val < pat.length - 1 - i.val
        have := j.isLt; omega
      have hf := hmono hlt
      have hfi := (f i').isLt
      have hfj := (f j').isLt
      show w.length - 1 - (f i').val < w.length - 1 - (f j').val
      omega
    · intro i j hij
      let i' : Fin pat.length := ⟨pat.length - 1 - i.val, by have := i.isLt; omega⟩
      let j' : Fin pat.length := ⟨pat.length - 1 - j.val, by have := j.isLt; omega⟩
      have hpi : (rcWord k pat)[i] = k + 1 - pat[i'] := rcWord_getElem k pat i.val i.isLt
      have hpj : (rcWord k pat)[j] = k + 1 - pat[j'] := rcWord_getElem k pat j.val j.isLt
      have hbi := hpat_mem pat[i'] (List.getElem_mem i'.isLt)
      have hbj := hpat_mem pat[j'] (List.getElem_mem j'.isLt)
      have hji : pat[j'] < pat[i'] := by omega
      have hwf := hord j' i' hji
      have hgi_eq : w.length - 1 - (g i).val = (f i').val := by
        have := (f i').isLt; simp only [g, i']; omega
      have hgj_eq : w.length - 1 - (g j).val = (f j').val := by
        have := (f j').isLt; simp only [g, j']; omega
      have hwgi : (rcWord n w)[g i] = n + 1 - w[f i'] := by
        have h1 := rcWord_getElem n w (g i).val (g i).isLt
        have h2 : w[w.length - 1 - (g i).val]'(by have := (g i).isLt; omega) = w[f i'] := by simp [hgi_eq]
        exact h1.trans (congrArg (fun x => n + 1 - x) h2)
      have hwgj : (rcWord n w)[g j] = n + 1 - w[f j'] := by
        have h1 := rcWord_getElem n w (g j).val (g j).isLt
        have h2 : w[w.length - 1 - (g j).val]'(by have := (g j).isLt; omega) = w[f j'] := by simp [hgj_eq]
        exact h1.trans (congrArg (fun x => n + 1 - x) h2)
      have hwbi := hw w[f i'] (List.getElem_mem (f i').isLt)
      have hwbj := hw w[f j'] (List.getElem_mem (f j').isLt)
      omega

lemma perm_mem_bounds {n : ℕ} {w : List ℕ} (hperm : w.Perm (List.range' 1 n)) :
    ∀ x ∈ w, 1 ≤ x ∧ x ≤ n := by
  intro x hx
  have h1 := hperm.subset hx
  rcases List.mem_range'.mp h1 with ⟨_, _, _⟩
  omega

lemma rcWord_isInv {n : ℕ} {w : List ℕ}
    (hperm : w.Perm (List.range' 1 n))
    (hinv : ∀ i < n, w.getD (w.getD i 0 - 1) 0 = i + 1) :
    ∀ i < n, (rcWord n w).getD ((rcWord n w).getD i 0 - 1) 0 = i + 1 := by
  have hwlen : w.length = n := by simpa using hperm.length_eq
  have hwmem := perm_mem_bounds hperm
  intro i hi
  have hj_lt : n - 1 - i < n := by omega
  have hget1 : (rcWord n w).getD i 0 = n + 1 - w[n - 1 - i]'(by omega) := by
    rw [List.getD_eq_getElem _ _ (by rw [rcWord_length]; omega)]
    rw [rcWord_getElem]
    simp [hwlen]
  rw [hget1]
  have hb := hwmem w[n - 1 - i] (List.getElem_mem (by omega))
  have hsub : n + 1 - w[n - 1 - i]'(by omega) - 1 = n - w[n - 1 - i]'(by omega) := by omega
  rw [hsub]
  rw [List.getD_eq_getElem _ _ (by rw [rcWord_length]; omega)]
  rw [rcWord_getElem]
  have hinv_j := hinv (n - 1 - i) hj_lt
  have h1 : w.getD (n - 1 - i) 0 = w[n - 1 - i]'(by omega) :=
    List.getD_eq_getElem _ _ (by omega)
  rw [h1] at hinv_j
  have h2 : w.getD (w[n - 1 - i]'(by omega) - 1) 0 = w[w[n - 1 - i]'(by omega) - 1]'(by omega) :=
    List.getD_eq_getElem _ _ (by omega)
  rw [h2] at hinv_j
  have hidx : w.length - 1 - (n - w[n - 1 - i]'(by omega)) = w[n - 1 - i]'(by omega) - 1 := by omega
  have hget2 : w[w.length - 1 - (n - w[n - 1 - i]'(by omega))]'(by omega) =
               w[w[n - 1 - i]'(by omega) - 1]'(by omega) := by simp [hidx]
  rw [hget2, hinv_j]
  omega

lemma inv_card_rc {n k : ℕ} {pat : List ℕ} (hpat : pat.Perm (List.range' 1 k)) :
    (involutionAvoiders n (rcWord k pat)).ncard = (involutionAvoiders n pat).ncard := by
  have hrc3412 : rcWord 4 [3, 4, 1, 2] = [3, 4, 1, 2] := by decide
  have hperm3412 : ([3, 4, 1, 2] : List ℕ).Perm (List.range' 1 4) := by decide
  have hrc_in : ∀ w ∈ involutionAvoiders n pat, rcWord n w ∈ involutionAvoiders n (rcWord k pat) := by
    intro w ⟨hperm, hinv, h3412, hpat_av⟩
    have hwmem := perm_mem_bounds hperm
    refine ⟨rcWord_perm hperm, rcWord_isInv hperm hinv, ?_, ?_⟩
    · rw [← hrc3412, rcWord_occurs_iff hwmem hperm3412]; exact h3412
    · rw [rcWord_occurs_iff hwmem hpat]; exact hpat_av
  have hrc_in' : ∀ w ∈ involutionAvoiders n (rcWord k pat), rcWord n w ∈ involutionAvoiders n pat := by
    intro w ⟨hperm, hinv, h3412, hpat_av⟩
    have hwmem := perm_mem_bounds hperm
    refine ⟨rcWord_perm hperm, rcWord_isInv hperm hinv, ?_, ?_⟩
    · rw [← hrc3412, rcWord_occurs_iff hwmem hperm3412]; exact h3412
    · intro hoc
      apply hpat_av
      have h1 := (rcWord_occurs_iff (perm_mem_bounds (rcWord_perm hperm)) hpat).mpr hoc
      rwa [rcWord_involutive hwmem] at h1
  refine (Set.ncard_congr (fun w _ => rcWord n w) hrc_in ?_ ?_).symm
  · intro w₁ w₂ hw₁ hw₂ heq
    have h1 := rcWord_involutive (perm_mem_bounds hw₁.1)
    have h2 := rcWord_involutive (perm_mem_bounds hw₂.1)
    rw [← h1, ← h2, heq]
  · intro w hw
    exact ⟨rcWord n w, hrc_in' w hw, rcWord_involutive (perm_mem_bounds hw.1)⟩

lemma inv_occurs_invPerm {n k : ℕ} {w pat patInv : List ℕ}
    (hwperm : w.Perm (List.range' 1 n))
    (hwinv : ∀ i < n, w.getD (w.getD i 0 - 1) 0 = i + 1)
    (hpat : pat.Perm (List.range' 1 k))
    (hpatInv : patInv.Perm (List.range' 1 k))
    (hdual : ∀ i : Fin pat.length, patInv[pat[i] - 1]'(by
      have := perm_mem_bounds hpat pat[i] (List.getElem_mem i.isLt)
      have hl : patInv.length = k := by simpa using hpatInv.length_eq
      omega) = i.val + 1) :
    occurs pat w ↔ occurs patInv w := by
  have hwlen : w.length = n := by simpa using hwperm.length_eq
  have hwmem := perm_mem_bounds hwperm
  have hpatlen : pat.length = k := by simpa using hpat.length_eq
  have hpatInvlen : patInv.length = k := by simpa using hpatInv.length_eq
  have hwinv_get : ∀ i : Fin w.length,
      w[w[i] - 1]'(by have := hwmem w[i] (List.getElem_mem i.isLt); omega) = i.val + 1 := by
    intro i
    have h := hwinv i.val (by omega)
    have hb := hwmem w[i] (List.getElem_mem i.isLt)
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    have hlt : w[i.val] - 1 < w.length := by change w[i] - 1 < w.length; omega
    rw [List.getD_eq_getElem _ _ hlt] at h
    exact h
  have hdual_symm : ∀ j : Fin patInv.length, pat[patInv[j] - 1]'(by
      have := perm_mem_bounds hpatInv patInv[j] (List.getElem_mem j.isLt)
      omega) = j.val + 1 := by
    intro j
    have hbj := perm_mem_bounds hpatInv patInv[j] (List.getElem_mem j.isLt)
    have hnodup : patInv.Nodup := hpatInv.nodup_iff.mpr List.nodup_range'
    let i : Fin pat.length := ⟨patInv[j] - 1, by omega⟩
    have hi := hdual i
    have hbi := perm_mem_bounds hpat pat[i] (List.getElem_mem i.isLt)
    have hval : patInv[pat[i] - 1]'(by omega) = patInv[j] := by
      rw [hi]
      show patInv[j] - 1 + 1 = patInv[j]
      omega
    have hidx : pat[i] - 1 = j.val := (List.Nodup.getElem_inj_iff hnodup).mp hval
    show pat[i] = j.val + 1
    omega
  rw [occurs_iff_strictMono hpat, occurs_iff_strictMono hpatInv]
  constructor
  · rintro ⟨f, hmono, hord⟩
    let g : Fin patInv.length → Fin w.length := fun j =>
      let idx : Fin pat.length := ⟨patInv[j] - 1, by have := perm_mem_bounds hpatInv patInv[j] (List.getElem_mem j.isLt); omega⟩
      ⟨w[f idx] - 1, by have := hwmem w[f idx] (List.getElem_mem (f idx).isLt); omega⟩
    refine ⟨g, ?_, ?_⟩
    · intro j₁ j₂ hj
      let i₁ : Fin pat.length := ⟨patInv[j₁] - 1, by have := perm_mem_bounds hpatInv patInv[j₁] (List.getElem_mem j₁.isLt); omega⟩
      let i₂ : Fin pat.length := ⟨patInv[j₂] - 1, by have := perm_mem_bounds hpatInv patInv[j₂] (List.getElem_mem j₂.isLt); omega⟩
      have h1 : pat[i₁] = j₁.val + 1 := hdual_symm j₁
      have h2 : pat[i₂] = j₂.val + 1 := hdual_symm j₂
      have hlt := hord i₁ i₂ (by omega)
      have hb1 := hwmem w[f i₁] (List.getElem_mem (f i₁).isLt)
      have hb2 := hwmem w[f i₂] (List.getElem_mem (f i₂).isLt)
      show w[f i₁] - 1 < w[f i₂] - 1
      omega
    · intro j₁ j₂ hlt
      let i₁ : Fin pat.length := ⟨patInv[j₁] - 1, by have := perm_mem_bounds hpatInv patInv[j₁] (List.getElem_mem j₁.isLt); omega⟩
      let i₂ : Fin pat.length := ⟨patInv[j₂] - 1, by have := perm_mem_bounds hpatInv patInv[j₂] (List.getElem_mem j₂.isLt); omega⟩
      have hi : i₁ < i₂ := by
        have hb1 := perm_mem_bounds hpatInv patInv[j₁] (List.getElem_mem j₁.isLt)
        show patInv[j₁] - 1 < patInv[j₂] - 1; omega
      have hfi : f i₁ < f i₂ := hmono hi
      have hwg1 : w[g j₁] = (f i₁).val + 1 := hwinv_get (f i₁)
      have hwg2 : w[g j₂] = (f i₂).val + 1 := hwinv_get (f i₂)
      rw [hwg1, hwg2]
      exact Nat.succ_lt_succ hfi
  · rintro ⟨f, hmono, hord⟩
    let g : Fin pat.length → Fin w.length := fun i =>
      let idx : Fin patInv.length := ⟨pat[i] - 1, by have := perm_mem_bounds hpat pat[i] (List.getElem_mem i.isLt); omega⟩
      ⟨w[f idx] - 1, by have := hwmem w[f idx] (List.getElem_mem (f idx).isLt); omega⟩
    refine ⟨g, ?_, ?_⟩
    · intro i₁ i₂ hi
      let j₁ : Fin patInv.length := ⟨pat[i₁] - 1, by have := perm_mem_bounds hpat pat[i₁] (List.getElem_mem i₁.isLt); omega⟩
      let j₂ : Fin patInv.length := ⟨pat[i₂] - 1, by have := perm_mem_bounds hpat pat[i₂] (List.getElem_mem i₂.isLt); omega⟩
      have h1 : patInv[j₁] = i₁.val + 1 := hdual i₁
      have h2 : patInv[j₂] = i₂.val + 1 := hdual i₂
      have hlt := hord j₁ j₂ (by omega)
      have hb1 := hwmem w[f j₁] (List.getElem_mem (f j₁).isLt)
      show w[f j₁] - 1 < w[f j₂] - 1
      omega
    · intro i₁ i₂ hlt
      let j₁ : Fin patInv.length := ⟨pat[i₁] - 1, by have := perm_mem_bounds hpat pat[i₁] (List.getElem_mem i₁.isLt); omega⟩
      let j₂ : Fin patInv.length := ⟨pat[i₂] - 1, by have := perm_mem_bounds hpat pat[i₂] (List.getElem_mem i₂.isLt); omega⟩
      have hj : j₁ < j₂ := by
        have hb1 := perm_mem_bounds hpat pat[i₁] (List.getElem_mem i₁.isLt)
        show pat[i₁] - 1 < pat[i₂] - 1; omega
      have hfj : f j₁ < f j₂ := hmono hj
      have hwg1 : w[g i₁] = (f j₁).val + 1 := hwinv_get (f j₁)
      have hwg2 : w[g i₂] = (f j₂).val + 1 := hwinv_get (f j₂)
      rw [hwg1, hwg2]
      exact Nat.succ_lt_succ hfj

lemma inv_card_invPerm {n k : ℕ} {pat patInv : List ℕ}
    (hpat : pat.Perm (List.range' 1 k))
    (hpatInv : patInv.Perm (List.range' 1 k))
    (hdual : ∀ i : Fin pat.length, patInv[pat[i] - 1]'(by
      have := perm_mem_bounds hpat pat[i] (List.getElem_mem i.isLt)
      have hl : patInv.length = k := by simpa using hpatInv.length_eq
      omega) = i.val + 1) :
    (involutionAvoiders n patInv).ncard = (involutionAvoiders n pat).ncard := by
  congr 1
  ext w
  simp only [involutionAvoiders, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun h => h4 ((inv_occurs_invPerm h1 h2 hpat hpatInv hdual).mp h)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun h => h4 ((inv_occurs_invPerm h1 h2 hpat hpatInv hdual).mpr h)⟩



-- ============================================================
-- Stage 2: Motzkin trees (MTree) and bijection with Inv_n(3412)
-- ============================================================

def isInvWord (w : List ℕ) : Prop :=
  ∀ i < w.length, w.getD (w.getD i 0 - 1) 0 = i + 1

inductive MBlock where
  | one : MBlock
  | wrap : List MBlock → MBlock

def bsize : MBlock → ℕ
  | MBlock.one => 1
  | MBlock.wrap σ => (σ.map bsize).sum + 2

def lsize (bs : List MBlock) : ℕ := (bs.map bsize).sum

lemma lsize_nil : lsize [] = 0 := rfl
lemma lsize_cons (b : MBlock) (bs : List MBlock) : lsize (b :: bs) = bsize b + lsize bs := rfl
lemma bsize_pos (b : MBlock) : 1 ≤ bsize b := by
  cases b <;> simp [bsize]

def shiftWord (d : ℕ) (w : List ℕ) : List ℕ := w.map (· + d)

def concatOsum : List (List ℕ) → List ℕ
  | [] => []
  | u :: us => u ++ shiftWord u.length (concatOsum us)

def bWord : MBlock → List ℕ
  | MBlock.one => [1]
  | MBlock.wrap σ => (lsize σ + 2) :: shiftWord 1 (concatOsum (σ.map bWord)) ++ [1]

def lWord (bs : List MBlock) : List ℕ := concatOsum (bs.map bWord)

lemma lWord_nil : lWord [] = [] := rfl

lemma shiftWord_length (d : ℕ) (w : List ℕ) : (shiftWord d w).length = w.length := by
  simp [shiftWord]

lemma shiftWord_perm (d n : ℕ) {w : List ℕ} (h : w.Perm (List.range' 1 n)) :
    (shiftWord d w).Perm (List.range' (1 + d) n) := by
  have h1 : (List.range' 1 n).map (· + d) = List.range' (1 + d) n := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range']
      omega
  simpa [shiftWord, h1] using h.map (· + d)

lemma range'_append (a m n : ℕ) :
    List.range' a m ++ List.range' (a + m) n = List.range' a (m + n) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    by_cases h : i < m
    · rw [List.getElem_append_left (by simpa using h)]
      simp
    · rw [List.getElem_append_right (by simpa using h)]
      simp only [List.getElem_range', List.length_range']
      omega

lemma concatOsum_length (ws : List (List ℕ)) :
    (concatOsum ws).length = (ws.map List.length).sum := by
  induction ws with
  | nil => rfl
  | cons u us ih =>
    simp [concatOsum, shiftWord_length, ih]

lemma bWord_length (b : MBlock) : (bWord b).length = bsize b := by
  match b with
  | MBlock.one => simp [bWord, bsize]
  | MBlock.wrap σ =>
    have hmap : (σ.map bWord).map List.length = σ.map bsize := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      exact bWord_length x
    simp only [bWord, bsize, lsize, List.length_cons, List.length_append, shiftWord_length,
               concatOsum_length, hmap, List.length_nil]

lemma lWord_length (bs : List MBlock) : (lWord bs).length = lsize bs := by
  have hmap : (bs.map bWord).map List.length = bs.map bsize := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    exact bWord_length x
  simp [lWord, lsize, concatOsum_length, hmap]

lemma lWord_cons (b : MBlock) (bs : List MBlock) :
    lWord (b :: bs) = bWord b ++ shiftWord (bsize b) (lWord bs) := by
  simp [lWord, concatOsum, bWord_length]

lemma concatOsum_perm {ws : List (List ℕ)}
    (h : ∀ u ∈ ws, u.Perm (List.range' 1 u.length)) :
    (concatOsum ws).Perm (List.range' 1 (concatOsum ws).length) := by
  induction ws with
  | nil => simp [concatOsum]
  | cons u us ih =>
    simp only [concatOsum, List.length_append, shiftWord_length]
    have hu := h u (List.mem_cons_self ..)
    have hus := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hsh := shiftWord_perm u.length (concatOsum us).length hus
    have hr := range'_append 1 u.length (concatOsum us).length
    rw [← hr]
    exact hu.append hsh

lemma bWord_perm (b : MBlock) : (bWord b).Perm (List.range' 1 (bsize b)) := by
  match b with
  | MBlock.one => simp [bWord, bsize]
  | MBlock.wrap σ =>
    have hσ_len : (concatOsum (σ.map bWord)).length = lsize σ := lWord_length σ
    have hσ : (concatOsum (σ.map bWord)).Perm (List.range' 1 (lsize σ)) := by
      rw [← hσ_len]
      apply concatOsum_perm
      intro u hu
      rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
      rw [bWord_length x]
      exact bWord_perm x
    have hsh : (shiftWord 1 (concatOsum (σ.map bWord))).Perm (List.range' 2 (lsize σ)) := by
      simpa using shiftWord_perm 1 (lsize σ) hσ
    have h1 : ((lsize σ + 2) :: shiftWord 1 (concatOsum (σ.map bWord)) ++ [1]).Perm
        ((lsize σ + 2) :: List.range' 2 (lsize σ) ++ [1]) :=
      (hsh.cons (lsize σ + 2)).append_right [1]
    have h2 : ((lsize σ + 2) :: (List.range' 2 (lsize σ) ++ [1])).Perm
        (1 :: (List.range' 2 (lsize σ) ++ [lsize σ + 2])) :=
      (List.Perm.cons _ (List.perm_append_singleton 1 _)).trans
        ((List.Perm.swap _ _ _).trans
          (List.Perm.cons _ (List.perm_append_singleton (lsize σ + 2) _).symm))
    have hcons : ((lsize σ + 2) :: shiftWord 1 (concatOsum (σ.map bWord)) ++ [1]).Perm
        (1 :: List.range' 2 (lsize σ) ++ [lsize σ + 2]) := h1.trans h2
    have hr : 1 :: List.range' 2 (lsize σ) ++ [lsize σ + 2] = List.range' 1 (lsize σ + 2) := by
      have hr1 : [1] ++ List.range' 2 (lsize σ) = List.range' 1 (1 + lsize σ) := by
        simpa using range'_append 1 1 (lsize σ)
      have hr2 : List.range' 1 (1 + lsize σ) ++ [lsize σ + 2] = List.range' 1 (lsize σ + 2) := by
        have := range'_append 1 (1 + lsize σ) 1
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
      simp [← hr2, ← hr1]
    rw [bWord, bsize]
    show (((lsize σ + 2) :: shiftWord 1 (concatOsum (σ.map bWord)) ++ [1]).Perm (List.range' 1 (lsize σ + 2)))
    rw [← hr]
    exact hcons

lemma lWord_perm (bs : List MBlock) : (lWord bs).Perm (List.range' 1 (lsize bs)) := by
  rw [← lWord_length bs]
  apply concatOsum_perm
  intro u hu
  rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
  rw [bWord_length x]
  exact bWord_perm x

lemma getD_eq_getElem {w : List ℕ} {i : ℕ} (hi : i < w.length) :
    w.getD i 0 = w[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

lemma isInvWord_osum {u v : List ℕ}
    (hu_perm : u.Perm (List.range' 1 u.length)) (hu_inv : isInvWord u)
    (hv_perm : v.Perm (List.range' 1 v.length)) (hv_inv : isInvWord v) :
    isInvWord (u ++ shiftWord u.length v) := by
  intro i hi
  have hlen : (u ++ shiftWord u.length v).length = u.length + v.length := by
    simp [shiftWord]
  by_cases hiu : i < u.length
  · have hget : (u ++ shiftWord u.length v).getD i 0 = u[i] := by
      rw [getD_eq_getElem hi, List.getElem_append_left hiu]
    have hbu := perm_mem_bounds hu_perm u[i] (List.getElem_mem hiu)
    have hinv_u := hu_inv i hiu
    rw [getD_eq_getElem hiu] at hinv_u
    rw [hget, getD_eq_getElem (by omega), List.getElem_append_left (by omega)]
    rwa [getD_eq_getElem (by omega)] at hinv_u
  · have hj : i - u.length < v.length := by omega
    have hget : (u ++ shiftWord u.length v).getD i 0 = v[i - u.length] + u.length := by
      rw [getD_eq_getElem hi, List.getElem_append_right (by omega)]
      simp [shiftWord]
    have hbv := perm_mem_bounds hv_perm v[i - u.length] (List.getElem_mem hj)
    have hinv_v := hv_inv (i - u.length) hj
    rw [getD_eq_getElem hj, getD_eq_getElem (by omega)] at hinv_v
    rw [hget, getD_eq_getElem (by omega), List.getElem_append_right (by omega)]
    have hidx : v[i - u.length] + u.length - 1 - u.length = v[i - u.length] - 1 := by omega
    simp only [shiftWord, List.getElem_map]
    have : v[v[i - u.length] + u.length - 1 - u.length]'(by omega) = v[v[i - u.length] - 1]'(by omega) := by
      simp [hidx]
    rw [this, hinv_v]
    omega

lemma isInvWord_wrap {u : List ℕ}
    (hu_perm : u.Perm (List.range' 1 u.length)) (hu_inv : isInvWord u) :
    isInvWord ((u.length + 2) :: shiftWord 1 u ++ [1]) := by
  intro i hi
  set w := (u.length + 2) :: shiftWord 1 u ++ [1]
  have hwlen : w.length = u.length + 2 := by simp [w, shiftWord]
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : w.getD 0 0 = u.length + 2 := by
      rw [getD_eq_getElem hi]; rfl
    rw [h0, getD_eq_getElem (by omega)]
    show ((u.length + 2) :: (shiftWord 1 u ++ [1]))[u.length + 1]'(by simp [shiftWord]) = 1
    simp [shiftWord]
  · by_cases hilast : i = u.length + 1
    · subst hilast
      have h1 : w.getD (u.length + 1) 0 = 1 := by
        rw [getD_eq_getElem hi]
        show ((u.length + 2) :: (shiftWord 1 u ++ [1]))[u.length + 1] = 1
        simp [shiftWord]
      rw [h1, getD_eq_getElem (by omega)]
      rfl
    · have hj : i - 1 < u.length := by omega
      have hget : w.getD i 0 = u[i - 1] + 1 := by
        rw [getD_eq_getElem hi]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        show (shiftWord 1 u ++ [1])[m]'(by simp [shiftWord]; omega) = u[m] + 1
        rw [List.getElem_append_left (by simp [shiftWord]; omega)]
        simp [shiftWord]
      have hbu := perm_mem_bounds hu_perm u[i - 1] (List.getElem_mem hj)
      have hinv_u := hu_inv (i - 1) hj
      rw [getD_eq_getElem hj, getD_eq_getElem (by omega)] at hinv_u
      rw [hget, getD_eq_getElem (by omega)]
      have hidx : u[i - 1] + 1 - 1 = (u[i - 1] - 1) + 1 := by omega
      have hstep : w[u[i - 1] + 1 - 1]'(by omega) = w[(u[i - 1] - 1) + 1]'(by omega) := by
        simp [hidx]
      rw [hstep]
      show (shiftWord 1 u ++ [1])[u[i - 1] - 1]'(by simp [shiftWord]; omega) = i + 1
      rw [List.getElem_append_left (by simp [shiftWord]; omega)]
      simp only [shiftWord, List.getElem_map]
      rw [hinv_u]; omega

lemma concatOsum_inv {ws : List (List ℕ)}
    (hp : ∀ u ∈ ws, u.Perm (List.range' 1 u.length))
    (hi : ∀ u ∈ ws, isInvWord u) :
    isInvWord (concatOsum ws) := by
  induction ws with
  | nil => intro i h; simp [concatOsum] at h
  | cons u us ih =>
    simp only [concatOsum]
    have hup := hp u (List.mem_cons_self ..)
    have hui := hi u (List.mem_cons_self ..)
    have husp := concatOsum_perm (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    have husi := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
                    (fun x hx => hi x (List.mem_cons_of_mem _ hx))
    exact isInvWord_osum hup hui husp husi

lemma bWord_inv (b : MBlock) : isInvWord (bWord b) := by
  match b with
  | MBlock.one =>
    intro i hi
    have hi0 : i = 0 := by simp [bWord] at hi; omega
    subst hi0; simp [bWord]
  | MBlock.wrap σ =>
    have hlen : (concatOsum (σ.map bWord)).length = lsize σ := lWord_length σ
    have hperm : (concatOsum (σ.map bWord)).Perm (List.range' 1 (concatOsum (σ.map bWord)).length) := by
      apply concatOsum_perm
      intro u hu
      rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
      rw [bWord_length x]; exact bWord_perm x
    have hinv : isInvWord (concatOsum (σ.map bWord)) := by
      apply concatOsum_inv
      · intro u hu; rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
        rw [bWord_length x]; exact bWord_perm x
      · intro u hu; rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
        exact bWord_inv x
    simpa [bWord, hlen] using isInvWord_wrap hperm hinv

lemma lWord_inv (bs : List MBlock) : isInvWord (lWord bs) := by
  apply concatOsum_inv
  · intro u hu; rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
    rw [bWord_length x]; exact bWord_perm x
  · intro u hu; rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
    exact bWord_inv x

-- Sum-indecomposable pattern splitting over direct sum u ++ shiftWord u.length v
def isSumIndecomp (pat : List ℕ) : Prop :=
  ∀ r, 1 ≤ r → r < pat.length → ∃ i : Fin pat.length, i.val < r ∧ pat[i] > r

lemma occurs_shiftWord {k d : ℕ} {pat w : List ℕ} (hpat : pat.Perm (List.range' 1 k)) :
    occurs pat (shiftWord d w) ↔ occurs pat w := by
  rw [occurs_iff_strictMono hpat, occurs_iff_strictMono hpat]
  constructor
  · rintro ⟨f, hmono, hord⟩
    refine ⟨fun i => ⟨(f i).val, by have := (f i).isLt; simp [shiftWord] at this; exact this⟩,
      fun i j hij => hmono hij, fun i j hij => ?_⟩
    have h := hord i j hij
    simp only [Fin.getElem_fin] at h ⊢
    simp only [shiftWord, List.getElem_map] at h
    omega
  · rintro ⟨f, hmono, hord⟩
    refine ⟨fun i => ⟨(f i).val, by simp [shiftWord]⟩,
      fun i j hij => hmono hij, fun i j hij => ?_⟩
    have h := hord i j hij
    simp only [Fin.getElem_fin] at h ⊢
    simp only [shiftWord, List.getElem_map]
    omega

lemma occurs_osum_of_indecomp {k : ℕ} {pat u v : List ℕ}
    (hpat : pat.Perm (List.range' 1 k)) (hind : isSumIndecomp pat)
    (hu : ∀ x ∈ u, x ≤ u.length) (hv : ∀ x ∈ v, 1 ≤ x) :
    occurs pat (u ++ shiftWord u.length v) ↔ occurs pat u ∨ occurs pat v := by
  rw [occurs_iff_strictMono hpat, occurs_iff_strictMono hpat, occurs_iff_strictMono hpat]
  constructor
  · rintro ⟨f, hmono, hord⟩
    by_cases hall_u : ∀ i : Fin pat.length, (f i).val < u.length
    · left
      refine ⟨fun i => ⟨(f i).val, hall_u i⟩, fun i j hij => hmono hij, fun i j hij => ?_⟩
      have h := hord i j hij
      simp only [Fin.getElem_fin] at h ⊢
      rwa [List.getElem_append_left (hall_u i), List.getElem_append_left (hall_u j)] at h
    · by_cases hall_v : ∀ i : Fin pat.length, u.length ≤ (f i).val
      · right
        refine ⟨fun i => ⟨(f i).val - u.length, by
            have := (f i).isLt; simp [shiftWord] at this; have := hall_v i; omega⟩,
          fun i j hij => by
            have h1 := hmono hij; have h2 := hall_v i; have h3 := hall_v j
            change (f i).val - u.length < (f j).val - u.length; omega,
          fun i j hij => ?_⟩
        have h := hord i j hij
        simp only [Fin.getElem_fin] at h ⊢
        rw [List.getElem_append_right (hall_v i), List.getElem_append_right (hall_v j)] at h
        simp only [shiftWord, List.getElem_map] at h
        omega
      · push Not at hall_u hall_v
        rcases hall_u with ⟨i₁, hi₁⟩
        rcases hall_v with ⟨i₀, hi₀⟩
        have hfin : ∃ r : ℕ, 1 ≤ r ∧ r < pat.length ∧
            (∀ i : Fin pat.length, i.val < r → (f i).val < u.length) ∧
            (∀ i : Fin pat.length, r ≤ i.val → u.length ≤ (f i).val) := by
          let S : Finset (Fin pat.length) := Finset.univ.filter (fun i => u.length ≤ (f i).val)
          have hSne : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
          let r0 := S.min' hSne
          have hr0_ge : u.length ≤ (f r0).val := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
          have hr0_pos : 1 ≤ r0.val := by
            by_contra h0
            have hle : r0 ≤ i₀ := show r0.val ≤ i₀.val by omega
            have : (f r0).val ≤ (f i₀).val := hmono.monotone hle
            omega
          refine ⟨r0.val, hr0_pos, r0.isLt, ?_, ?_⟩
          · intro i hi
            by_contra hge
            push Not at hge
            have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
            have := Finset.min'_le S i hmem
            exact Nat.not_lt.mpr this hi
          · intro i hi
            have : (f r0).val ≤ (f i).val := hmono.monotone hi
            omega
        rcases hfin with ⟨r, hr1, hr2, hlt_r, hge_r⟩
        have hpat_lt : ∀ i j : Fin pat.length, i.val < r → r ≤ j.val → pat[i] < pat[j] := by
          intro i j hi hj
          by_contra hge
          push Not at hge
          have hne : pat[i] ≠ pat[j] := by
            intro heq
            have hnod : pat.Nodup := hpat.nodup_iff.mpr List.nodup_range'
            have := (List.nodup_iff_injective_getElem.mp hnod) heq
            have : i.val = j.val := congrArg Fin.val this
            omega
          have hlt_ji : pat[j] < pat[i] := by omega
          have hw := hord j i hlt_ji
          have hwi : (u ++ shiftWord u.length v)[f i] ≤ u.length := by
            simp only [Fin.getElem_fin]
            rw [List.getElem_append_left (hlt_r i hi)]
            exact hu _ (List.getElem_mem _)
          have hwj : u.length + 1 ≤ (u ++ shiftWord u.length v)[f j] := by
            simp only [Fin.getElem_fin]
            rw [List.getElem_append_right (hge_r j hj)]
            simp only [shiftWord, List.getElem_map]
            have hjv : (f j).val - u.length < v.length := by
              have := (f j).isLt; simp [shiftWord] at this; have := hge_r j hj; omega
            have := hv v[(f j).val - u.length] (List.getElem_mem hjv)
            omega
          omega
        rcases hind r hr1 hr2 with ⟨i, hi_lt, hi_gt⟩
        have hk : k = pat.length := by have := hpat.length_eq; simp at this; omega
        let T : Finset (Fin pat.length) := Finset.univ.filter (fun j => r ≤ j.val)
        have hTcard : T.card = pat.length - r := by
          have hbij : T.card = (Finset.Ico r pat.length).card := by
            apply Finset.card_bij (fun j _ => j.val)
            · intro j hj; simp [T] at hj; exact Finset.mem_Ico.mpr ⟨hj, j.isLt⟩
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro m hm; simp at hm
              exact ⟨⟨m, hm.2⟩, by simp [T, hm.1], rfl⟩
          rw [hbij, Nat.card_Ico]
        have hinj : Set.InjOn (fun j : Fin pat.length => pat[j]) T := by
          intro j₁ _ j₂ _ heq
          have hnod : pat.Nodup := hpat.nodup_iff.mpr List.nodup_range'
          exact (List.nodup_iff_injective_getElem.mp hnod) heq
        have hsub : T.image (fun j : Fin pat.length => pat[j]) ⊆ Finset.Ioc pat[i] pat.length := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          have hjr : r ≤ j.val := (Finset.mem_filter.mp hj).2
          have hlt := hpat_lt i j hi_lt hjr
          have hbd := perm_mem_bounds hpat pat[j] (List.getElem_mem j.isLt)
          exact Finset.mem_Ioc.mpr ⟨hlt, by omega⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj, hTcard, Nat.card_Ioc] at hle
        omega
  · rintro (⟨f, hmono, hord⟩ | ⟨f, hmono, hord⟩)
    · refine ⟨fun i => ⟨(f i).val, by simp; omega⟩, fun i j hij => hmono hij, fun i j hij => ?_⟩
      simp only [Fin.getElem_fin]
      rw [List.getElem_append_left (f i).isLt, List.getElem_append_left (f j).isLt]
      exact hord i j hij
    · refine ⟨fun i => ⟨u.length + (f i).val, by simp [shiftWord]⟩,
        fun i j hij => by
          have := hmono hij; change u.length + (f i).val < u.length + (f j).val; omega,
        fun i j hij => ?_⟩
      simp only [Fin.getElem_fin]
      rw [List.getElem_append_right (Nat.le_add_right u.length (f i).val),
          List.getElem_append_right (Nat.le_add_right u.length (f j).val)]
      simp only [Nat.add_sub_cancel_left, shiftWord, List.getElem_map]
      have h := hord i j hij
      simp only [Fin.getElem_fin] at h
      omega


lemma isSumIndecomp_3412 : isSumIndecomp [3, 4, 1, 2] := by
  intro r hr1 hr2
  simp only [List.length_cons, List.length_nil] at hr2
  interval_cases r
  · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
  · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
  · exact ⟨⟨1, by decide⟩, by decide, by decide⟩

lemma perm_3412 : ([3, 4, 1, 2] : List ℕ).Perm (List.range' 1 4) := by decide

lemma bWord_avoids_3412 (b : MBlock) : ¬ occurs [3, 4, 1, 2] (bWord b) := by
  match b with
  | MBlock.one =>
    rw [occurs_iff_strictMono perm_3412]
    rintro ⟨f, hmono, _⟩
    have h0 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val :=
      hmono (show (⟨0, by decide⟩ : Fin 4) < ⟨1, by decide⟩ by decide)
    have h1 : (f ⟨1, by decide⟩).val < (bWord MBlock.one).length := (f ⟨1, by decide⟩).isLt
    simp only [bWord, List.length_cons, List.length_nil] at h1
    omega
  | MBlock.wrap σ =>
    have hσ_avoid : ¬ occurs [3, 4, 1, 2] (lWord σ) := by
      have hgo : ∀ (ws : List (List ℕ)),
          (∀ u ∈ ws, u.Perm (List.range' 1 u.length)) →
          (∀ u ∈ ws, ¬ occurs [3, 4, 1, 2] u) →
          ¬ occurs [3, 4, 1, 2] (concatOsum ws) := by
        intro ws hp ha
        induction ws with
        | nil =>
          rw [occurs_iff_strictMono perm_3412]
          rintro ⟨f, _, _⟩
          have := (f ⟨0, by decide⟩).isLt
          simp [concatOsum] at this
        | cons u us ih =>
          simp only [concatOsum]
          have hup := hp u (List.mem_cons_self ..)
          have hua := ha u (List.mem_cons_self ..)
          have husp := concatOsum_perm (fun x hx => hp x (List.mem_cons_of_mem _ hx))
          have husa := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
                          (fun x hx => ha x (List.mem_cons_of_mem _ hx))
          rw [occurs_osum_of_indecomp perm_3412 isSumIndecomp_3412
                (fun x hx => (perm_mem_bounds hup x hx).2)
                (fun x hx => (perm_mem_bounds husp x hx).1)]
          exact not_or.mpr ⟨hua, husa⟩
      apply hgo
      · intro u hu; rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
        rw [bWord_length x]; exact bWord_perm x
      · intro u hu; rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
        exact bWord_avoids_3412 x
    rw [bWord]; change ¬ occurs [3, 4, 1, 2] (((lsize σ + 2) :: shiftWord 1 (lWord σ)) ++ [1])
    set u := lWord σ
    set w := ((lsize σ + 2) :: shiftWord 1 u) ++ [1]
    have hulen : u.length = lsize σ := lWord_length σ
    have hwlen : w.length = lsize σ + 2 := by simp [w, shiftWord, hulen]
    have hbp : w.Perm (List.range' 1 (lsize σ + 2)) := by
      have h := bWord_perm (MBlock.wrap σ); rw [bWord, bsize] at h; exact h
    rw [occurs_iff_strictMono perm_3412]
    rintro ⟨f, hmono, hord⟩
    have hf0 : 0 < (f ⟨0, by decide⟩).val := by
      by_contra h0
      have h0eq : (f ⟨0, by decide⟩).val = 0 := by omega
      have hlt := hord ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      have hval0 : w[f ⟨0, by decide⟩] = lsize σ + 2 := by
        simp only [Fin.getElem_fin, h0eq]; rfl
      have hval1 : w[f ⟨1, by decide⟩] ≤ lsize σ + 2 :=
        (perm_mem_bounds hbp _ (List.getElem_mem _)).2
      omega
    have hf3 : (f ⟨3, by decide⟩).val < lsize σ + 1 := by
      by_contra hge
      have h3eq : (f ⟨3, by decide⟩).val = lsize σ + 1 := by
        have := (f ⟨3, by decide⟩).isLt; omega
      have hlt := hord ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
      have hval3 : w[f ⟨3, by decide⟩] = 1 := by
        simp only [Fin.getElem_fin, h3eq]
        show (((lsize σ + 2) :: shiftWord 1 u) ++ [1])[lsize σ + 1]'(by simp [shiftWord, hulen]) = 1
        simp [shiftWord, hulen]
      have hval2 : 1 ≤ w[f ⟨2, by decide⟩] :=
        (perm_mem_bounds hbp _ (List.getElem_mem _)).1
      omega
    apply hσ_avoid
    rw [occurs_iff_strictMono perm_3412]
    have hmid : ∀ i : Fin 4, 1 ≤ (f i).val ∧ (f i).val ≤ lsize σ := by
      intro i
      have hle0 : (f ⟨0, by decide⟩).val ≤ (f i).val :=
        Fin.le_iff_val_le_val.mp (hmono.monotone (show (⟨0, by decide⟩ : Fin 4) ≤ i by exact Nat.zero_le _))
      have hle3 : (f i).val ≤ (f ⟨3, by decide⟩).val :=
        Fin.le_iff_val_le_val.mp (hmono.monotone (show i ≤ (⟨3, by decide⟩ : Fin 4) by have := i.isLt; exact Nat.le_of_lt_succ this))
      omega
    refine ⟨fun i => ⟨(f i).val - 1, by have := hmid i; omega⟩, ?_, ?_⟩
    · intro i j hij
      have h1 : (f i).val < (f j).val := hmono hij
      have hi := hmid i; have hj := hmid j
      change (f i).val - 1 < (f j).val - 1; omega
    · intro i j hij
      have hlt := hord i j hij
      have hget : ∀ k : Fin 4, w[f k] = u[(f k).val - 1]'(by have := hmid k; omega) + 1 := by
        intro k
        have hk := hmid k
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (f k).val ≠ 0)
        simp only [Fin.getElem_fin, hm, Nat.succ_sub_one]
        show (((lsize σ + 2) :: shiftWord 1 u) ++ [1])[m + 1]'(by simp [shiftWord, hulen]; omega) =
          u[m]'(by omega) + 1
        rw [List.getElem_append_left (by simp [shiftWord, hulen]; omega)]
        simp [shiftWord]
      rw [hget i, hget j] at hlt
      simp only [Fin.getElem_fin]
      omega

lemma lWord_avoids_3412 (bs : List MBlock) : ¬ occurs [3, 4, 1, 2] (lWord bs) := by
  induction bs with
  | nil =>
    rw [occurs_iff_strictMono perm_3412]
    rintro ⟨f, _, _⟩
    have := (f ⟨0, by decide⟩).isLt
    simp [lWord, concatOsum] at this
  | cons b bs ih =>
    rw [lWord_cons, ← bWord_length b]
    rw [occurs_osum_of_indecomp perm_3412 isSumIndecomp_3412
          (fun x hx => by rw [bWord_length b]; exact (perm_mem_bounds (bWord_perm b) x hx).2)
          (fun x hx => (perm_mem_bounds (lWord_perm bs) x hx).1)]
    exact not_or.mpr ⟨bWord_avoids_3412 b, ih⟩

lemma shiftWord_injective (d : ℕ) {u v : List ℕ} (h : shiftWord d u = shiftWord d v) : u = v := by
  have hlen : u.length = v.length := by
    have := congrArg List.length h; simp [shiftWord] at this; exact this
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hget := congrArg (fun l => l[i]?) h
  simp [shiftWord, hi1, hi2] at hget
  exact hget

lemma lWord_head_one (bs : List MBlock) :
    (lWord (MBlock.one :: bs))[0]'(by rw [lWord_length, lsize_cons, bsize]; omega) = 1 := by
  simp [lWord_cons, bWord]

lemma lWord_head_wrap (σ bs : List MBlock) :
    (lWord (MBlock.wrap σ :: bs))[0]'(by rw [lWord_length, lsize_cons, bsize]; omega) = lsize σ + 2 := by
  simp [lWord_cons, bWord]

lemma lWord_injective : Function.Injective lWord := by
  intro bs₁ bs₂ h
  suffices ∀ n, ∀ bs₁ bs₂ : List MBlock, lsize bs₁ = n → lWord bs₁ = lWord bs₂ → bs₁ = bs₂ by
    exact this (lsize bs₁) bs₁ bs₂ rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs₁ bs₂ hsz heq
    have hsz2 : lsize bs₂ = n := by
      rw [← lWord_length bs₂, ← heq, lWord_length bs₁, hsz]
    cases bs₁ with
    | nil =>
      cases bs₂ with
      | nil => rfl
      | cons b₂ t₂ =>
        have := bsize_pos b₂
        simp [lsize] at hsz hsz2; omega
    | cons b₁ t₁ =>
      cases bs₂ with
      | nil =>
        have := bsize_pos b₁
        simp [lsize] at hsz hsz2; omega
      | cons b₂ t₂ =>
        have hpos1 : 0 < (lWord (b₁ :: t₁)).length := by
          rw [lWord_length, lsize_cons]; have := bsize_pos b₁; omega
        have hpos2 : 0 < (lWord (b₂ :: t₂)).length := by
          rw [lWord_length, lsize_cons]; have := bsize_pos b₂; omega
        have hhead : (lWord (b₁ :: t₁))[0]'hpos1 = (lWord (b₂ :: t₂))[0]'hpos2 := by
          simp [heq]
        cases b₁ with
        | one =>
          cases b₂ with
          | one =>
            have ht : lWord t₁ = lWord t₂ := by
              have hdrop := congrArg (List.drop 1) heq
              simp only [lWord_cons, bWord, bsize, List.singleton_append, List.drop_succ_cons,
                         List.drop_zero] at hdrop
              exact shiftWord_injective 1 hdrop
            have ht_eq := ih (lsize t₁) (by rw [lsize_cons, bsize] at hsz; omega) t₁ t₂ rfl ht
            rw [ht_eq]
          | wrap σ₂ =>
            simp only [lWord_head_one, lWord_head_wrap] at hhead
            omega
        | wrap σ₁ =>
          cases b₂ with
          | one =>
            simp only [lWord_head_wrap, lWord_head_one] at hhead
            omega
          | wrap σ₂ =>
            simp only [lWord_head_wrap] at hhead
            have hσsz : lsize σ₁ = lsize σ₂ := by omega
            have htake := congrArg (List.take (lsize σ₁ + 2)) heq
            have hdrop := congrArg (List.drop (lsize σ₁ + 2)) heq
            have hb1len : (bWord (MBlock.wrap σ₁)).length = lsize σ₁ + 2 := by
              rw [bWord_length, bsize]; rfl
            have hb2len : (bWord (MBlock.wrap σ₂)).length = lsize σ₁ + 2 := by
              rw [bWord_length, bsize]; change lsize σ₂ + 2 = lsize σ₁ + 2; omega
            rw [lWord_cons, lWord_cons] at htake hdrop
            rw [List.take_left' hb1len, List.take_left' hb2len] at htake
            rw [List.drop_left' hb1len, List.drop_left' hb2len] at hdrop
            have ht : lWord t₁ = lWord t₂ := by
              rw [bsize, bsize] at hdrop
              change shiftWord (lsize σ₁ + 2) (lWord t₁) = shiftWord (lsize σ₂ + 2) (lWord t₂) at hdrop
              rw [hσsz] at hdrop
              exact shiftWord_injective (lsize σ₂ + 2) hdrop
            have hσ_word : lWord σ₁ = lWord σ₂ := by
              have h1 := congrArg (fun l => (l.drop 1).take (lsize σ₁)) htake
              rw [bWord, bWord] at h1
              change ((((lsize σ₁ + 2) :: shiftWord 1 (lWord σ₁)) ++ [1]).drop 1).take (lsize σ₁) =
                     ((((lsize σ₂ + 2) :: shiftWord 1 (lWord σ₂)) ++ [1]).drop 1).take (lsize σ₁) at h1
              simp only [List.cons_append, List.drop_succ_cons, List.drop_zero] at h1
              have hl1 : (shiftWord 1 (lWord σ₁)).length = lsize σ₁ := by
                rw [shiftWord_length, lWord_length]
              have hl2 : (shiftWord 1 (lWord σ₂)).length = lsize σ₁ := by
                rw [shiftWord_length, lWord_length, hσsz]
              rw [List.take_left' hl1, List.take_left' hl2] at h1
              exact shiftWord_injective 1 h1
            have hsz_unfold : lsize σ₁ + 2 + lsize t₁ = n := by
              simpa [lsize_cons, bsize, lsize] using hsz
            have hσ_eq := ih (lsize σ₁) (by omega) σ₁ σ₂ rfl hσ_word
            have ht_eq := ih (lsize t₁) (by omega) t₁ t₂ rfl ht
            rw [hσ_eq, ht_eq]

lemma lWord_surjective : ∀ n, ∀ w : List ℕ,
    w.Perm (List.range' 1 n) → isInvWord w → ¬ occurs [3, 4, 1, 2] w →
    ∃ bs : List MBlock, lsize bs = n ∧ lWord bs = w := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hperm hinv havoid
    have hwlen : w.length = n := by have := hperm.length_eq; simpa using this
    cases n with
    | zero =>
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero hwlen
      exact ⟨[], rfl, hw0.symm⟩
    | succ m =>
      set a := w[0]'(by omega) with ha_def
      have ha_bd : 1 ≤ a ∧ a ≤ m + 1 := perm_mem_bounds hperm a (List.getElem_mem (by omega))
      have hwa : w[a - 1]'(by omega) = 1 := by
        have h := hinv 0 (by omega)
        have h0 : w.getD 0 0 = a := getD_eq_getElem (by omega)
        rw [h0] at h
        rwa [getD_eq_getElem (by omega)] at h
      have hprefix_le : ∀ i (hi : i < a), w[i]'(by omega) ≤ a := by
        intro i hi
        by_contra hgt
        push Not at hgt
        have hi_pos : 0 < i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          subst hi0; omega
        have hi_lt : i < a - 1 := by
          by_contra hge
          have hieq : i = a - 1 := by omega
          subst hieq; omega
        set b := w[i]'(by omega) with hb_def
        have hb_bd : 1 ≤ b ∧ b ≤ m + 1 := perm_mem_bounds hperm b (List.getElem_mem (by omega))
        have hwb : w[b - 1]'(by omega) = i + 1 := by
          have h := hinv i (by omega)
          have h1 : w.getD i 0 = b := getD_eq_getElem (by omega)
          rw [h1] at h
          rwa [getD_eq_getElem (by omega)] at h
        apply havoid
        rw [occurs_iff_strictMono perm_3412]
        let idx : Fin 4 → Fin w.length := fun k =>
          match k.val with
          | 0 => ⟨0, by omega⟩
          | 1 => ⟨i, by omega⟩
          | 2 => ⟨a - 1, by omega⟩
          | _ => ⟨b - 1, by omega⟩
        refine ⟨idx, ?_, ?_⟩
        · intro x y hxy
          fin_cases x <;> fin_cases y <;> simp [idx] at hxy ⊢ <;> omega
        · intro x y hxy
          fin_cases x <;> fin_cases y <;> simp [idx] at hxy ⊢
          all_goals
            change _ < _
            first | omega | (rw [hwa]; omega) | (rw [hwb]; omega) | (rw [hwa, hwb]; omega)
      have hsuffix_gt : ∀ j (hj : a ≤ j) (hjn : j < w.length), a < w[j]'hjn := by
        intro j hj hjn
        by_contra hle
        push Not at hle
        have hbd := perm_mem_bounds hperm w[j] (List.getElem_mem hjn)
        have hinv_j := hinv j hjn
        have hj0 : w.getD j 0 = w[j]'hjn := getD_eq_getElem hjn
        rw [hj0] at hinv_j
        rw [getD_eq_getElem (by omega)] at hinv_j
        have hle2 := hprefix_le (w[j] - 1) (by omega)
        omega
      let rest : List ℕ := (w.drop a).map (· - a)
      have hrest_len : rest.length = m + 1 - a := by simp [rest, hwlen]
      have hrest_perm : rest.Perm (List.range' 1 (m + 1 - a)) := by
        have hnod_w : w.Nodup := hperm.nodup_iff.mpr List.nodup_range'
        have hnod_drop : (w.drop a).Nodup := hnod_w.sublist (List.drop_sublist a w)
        have hnod_rest : rest.Nodup := by
          rw [List.nodup_map_iff_inj_on hnod_drop]
          intro x hx y hy hxy
          rcases List.mem_iff_getElem.mp hx with ⟨ix, hix, rfl⟩
          rcases List.mem_iff_getElem.mp hy with ⟨iy, hiy, rfl⟩
          rw [List.getElem_drop] at hxy ⊢
          have hxgt := hsuffix_gt (a + ix) (by omega) (by simp at hix; omega)
          have hygt := hsuffix_gt (a + iy) (by omega) (by simp at hiy; omega)
          omega
        refine (List.perm_ext_iff_of_nodup hnod_rest List.nodup_range').mpr ?_
        intro x
        constructor
        · intro hx
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          rcases List.mem_iff_getElem.mp hy with ⟨iy, hiy, rfl⟩
          rw [List.getElem_drop]
          have hiy' : a + iy < w.length := by simp at hiy; omega
          have hygt := hsuffix_gt (a + iy) (by omega) hiy'
          have hybd := perm_mem_bounds hperm (w[a + iy]'hiy') (List.getElem_mem hiy')
          exact List.mem_range'.mpr ⟨w[a + iy]'hiy' - a - 1, by omega, by omega⟩
        · intro hx
          rcases List.mem_range'.mp hx with ⟨j, hj, rfl⟩
          have hmem_r : 1 + j + a ∈ List.range' 1 (m + 1) :=
            List.mem_range'.mpr ⟨a + j, by omega, by omega⟩
          have hmem_w : 1 + j + a ∈ w := hperm.symm.subset hmem_r
          rcases List.mem_iff_getElem.mp hmem_w with ⟨idx, hidx, hval⟩
          have hidx_ge : a ≤ idx := by
            by_contra hlt; push Not at hlt
            have := hprefix_le idx hlt; omega
          refine List.mem_map.mpr ⟨w[idx], ?_, by omega⟩
          have : idx - a < (w.drop a).length := by simp; omega
          have hget : (w.drop a)[idx - a] = w[idx] := by
            rw [List.getElem_drop]; congr 1; omega
          rw [← hget]
          exact List.getElem_mem this
      have hrest_inv : isInvWord rest := by
        intro i hi
        have hi' : i < m + 1 - a := by omega
        have hget : rest[i] = w[a + i]'(by omega) - a := by
          simp [rest]
        have hgt := hsuffix_gt (a + i) (by omega) (by omega)
        have hbd := perm_mem_bounds hperm (w[a + i]'(by omega)) (List.getElem_mem (by omega))
        have hinv_ai := hinv (a + i) (by omega)
        have hai0 : w.getD (a + i) 0 = w[a + i]'(by omega) := getD_eq_getElem (by omega)
        rw [hai0] at hinv_ai
        rw [getD_eq_getElem (by omega)] at hinv_ai
        have hri0 : rest.getD i 0 = rest[i]'hi := getD_eq_getElem hi
        rw [hri0, hget, getD_eq_getElem (by omega)]
        simp only [rest, List.getElem_map, List.getElem_drop]
        have heq_idx : a + (w[a + i]'(by omega) - a - 1) = w[a + i]'(by omega) - 1 := by omega
        have hstep : w[a + (w[a + i]'(by omega) - a - 1)]'(by omega) = w[w[a + i]'(by omega) - 1]'(by omega) := by
          simp [heq_idx]
        rw [hstep, hinv_ai]; omega
      have hrest_avoid : ¬ occurs [3, 4, 1, 2] rest := by
        intro hocc
        apply havoid
        have hsh : occurs [3, 4, 1, 2] (w.drop a) := by
          have heq_drop : w.drop a = shiftWord a rest := by
            apply List.ext_getElem
            · simp [rest, shiftWord]
            · intro i hi1 hi2
              simp only [shiftWord, rest, List.getElem_map, List.getElem_drop]
              have := hsuffix_gt (a + i) (by omega) (by simp at hi1; omega)
              omega
          rw [heq_drop, occurs_shiftWord perm_3412]
          exact hocc
        rw [occurs_iff_strictMono perm_3412] at hsh ⊢
        rcases hsh with ⟨f, hmono, hord⟩
        refine ⟨fun i => ⟨a + (f i).val, by have := (f i).isLt; simp at this; omega⟩,
          fun i j hij => by have := hmono hij; change a + (f i).val < a + (f j).val; omega,
          fun i j hij => ?_⟩
        have h := hord i j hij
        simp only [Fin.getElem_fin, List.getElem_drop] at h ⊢
        exact h
      obtain ⟨bs_rest, hrest_sz, hrest_w⟩ := ih (m + 1 - a) (by omega) rest hrest_perm hrest_inv hrest_avoid
      have hw_split : w = w.take a ++ shiftWord a (lWord bs_rest) := by
        rw [hrest_w]
        have hdrop_eq : shiftWord a rest = w.drop a := by
          apply List.ext_getElem
          · simp [shiftWord, rest]
          · intro i hi1 hi2
            simp only [shiftWord, rest, List.getElem_map, List.getElem_drop]
            have := hsuffix_gt (a + i) (by omega) (by simp at hi2; omega)
            omega
        rw [hdrop_eq, List.take_append_drop]
      by_cases ha1 : a = 1
      · refine ⟨MBlock.one :: bs_rest, by rw [lsize_cons, bsize, hrest_sz, ha1]; omega, ?_⟩
        rw [lWord_cons, bWord, bsize, hw_split, ha1]
        have htake1 : w.take 1 = [1] := by
          apply List.ext_getElem
          · simp [hwlen]
          · intro i hi1 hi2
            have hi0 : i = 0 := by simp at hi2; omega
            subst hi0; simp [List.getElem_take]; exact ha1
        rw [htake1]
      · let mid : List ℕ := ((w.take (a - 1)).drop 1).map (· - 1)
        have hmid_len : mid.length = a - 2 := by simp [mid, hwlen]; omega
        have hmid_gt1 : ∀ j (hj : j < a - 2), 1 < w[1 + j]'(by omega) ∧ w[1 + j]'(by omega) < a := by
          intro j hj
          have hbd := perm_mem_bounds hperm (w[1 + j]'(by omega)) (List.getElem_mem (by omega))
          have hle := hprefix_le (1 + j) (by omega)
          have hnod : w.Nodup := hperm.nodup_iff.mpr List.nodup_range'
          have hne0 : w[1 + j]'(by omega) ≠ w[0]'(by omega) := by
            intro heq
            have hinj := List.nodup_iff_injective_getElem.mp hnod
            have : (⟨1 + j, by omega⟩ : Fin w.length) = ⟨0, by omega⟩ := hinj heq
            have : 1 + j = 0 := congrArg Fin.val this
            omega
          have hnea : w[1 + j]'(by omega) ≠ w[a - 1]'(by omega) := by
            intro heq
            have hinj := List.nodup_iff_injective_getElem.mp hnod
            have : (⟨1 + j, by omega⟩ : Fin w.length) = ⟨a - 1, by omega⟩ := hinj heq
            have : 1 + j = a - 1 := congrArg Fin.val this
            omega
          rw [hwa] at hnea
          rw [← ha_def] at hne0
          exact ⟨by omega, by omega⟩
        have hmid_perm : mid.Perm (List.range' 1 (a - 2)) := by
          have hnod_w : w.Nodup := hperm.nodup_iff.mpr List.nodup_range'
          have hnod_sub : ((w.take (a - 1)).drop 1).Nodup :=
            (hnod_w.sublist (List.take_sublist _ w)).sublist (List.drop_sublist _ _)
          have hnod_mid : mid.Nodup := by
            rw [List.nodup_map_iff_inj_on hnod_sub]
            intro x hx y hy hxy
            rcases List.mem_iff_getElem.mp hx with ⟨ix, hix, rfl⟩
            rcases List.mem_iff_getElem.mp hy with ⟨iy, hiy, rfl⟩
            simp only [List.getElem_drop, List.getElem_take] at hxy ⊢
            have hx1 := hmid_gt1 ix (by simp [hwlen] at hix; omega)
            have hy1 := hmid_gt1 iy (by simp [hwlen] at hiy; omega)
            omega
          refine (List.perm_ext_iff_of_nodup hnod_mid List.nodup_range').mpr ?_
          intro x
          constructor
          · intro hx
            rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
            rcases List.mem_iff_getElem.mp hy with ⟨iy, hiy, rfl⟩
            simp only [List.getElem_drop, List.getElem_take]
            have hiy' : iy < a - 2 := by simp [hwlen] at hiy; omega
            have h1 := hmid_gt1 iy hiy'
            exact List.mem_range'.mpr ⟨w[1 + iy]'(by omega) - 2, by omega, by omega⟩
          · intro hx
            rcases List.mem_range'.mp hx with ⟨j, hj, rfl⟩
            have hmem_r : 1 + j + 1 ∈ List.range' 1 (m + 1) :=
              List.mem_range'.mpr ⟨1 + j, by omega, by omega⟩
            have hmem_w : 1 + j + 1 ∈ w := hperm.symm.subset hmem_r
            rcases List.mem_iff_getElem.mp hmem_w with ⟨idx, hidx, hval⟩
            have hidx_lt : idx < a := by
              by_contra hge; push Not at hge
              have := hsuffix_gt idx hge hidx; omega
            have hidx_pos : 0 < idx := by
              by_contra h0; have hidx0 : idx = 0 := by omega
              have : w[idx] = a := by simp [hidx0, ha_def]
              omega
            have hidx_lt2 : idx < a - 1 := by
              by_contra hge; have hidxa : idx = a - 1 := by omega
              have : w[idx] = 1 := by simp [hidxa, hwa]
              omega
            refine List.mem_map.mpr ⟨w[idx], ?_, by omega⟩
            have hsublen : idx - 1 < ((w.take (a - 1)).drop 1).length := by simp [hwlen]; omega
            have hget : ((w.take (a - 1)).drop 1)[idx - 1] = w[idx] := by
              simp only [List.getElem_drop, List.getElem_take]; congr 1; omega
            rw [← hget]
            exact List.getElem_mem hsublen
        have hmid_inv : isInvWord mid := by
          intro i hi
          have hi' : i < a - 2 := by omega
          have hget : mid[i] = w[1 + i]'(by omega) - 1 := by
            simp only [mid, List.getElem_map, List.getElem_drop, List.getElem_take]
          have h1 := hmid_gt1 i hi'
          have hinv_1i := hinv (1 + i) (by omega)
          have h1i0 : w.getD (1 + i) 0 = w[1 + i]'(by omega) := getD_eq_getElem (by omega)
          rw [h1i0] at hinv_1i
          rw [getD_eq_getElem (by omega)] at hinv_1i
          have hmi0 : mid.getD i 0 = mid[i]'hi := getD_eq_getElem hi
          rw [hmi0, hget, getD_eq_getElem (by omega)]
          simp only [mid, List.getElem_map, List.getElem_drop, List.getElem_take]
          have heq_idx : 1 + (w[1 + i]'(by omega) - 1 - 1) = w[1 + i]'(by omega) - 1 := by omega
          have hstep : w[1 + (w[1 + i]'(by omega) - 1 - 1)]'(by omega) = w[w[1 + i]'(by omega) - 1]'(by omega) := by
            simp [heq_idx]
          rw [hstep, hinv_1i]; omega
        have hmid_avoid : ¬ occurs [3, 4, 1, 2] mid := by
          intro hocc
          apply havoid
          have hsh : occurs [3, 4, 1, 2] ((w.take (a - 1)).drop 1) := by
            have heq_sub : (w.take (a - 1)).drop 1 = shiftWord 1 mid := by
              apply List.ext_getElem
              · simp [shiftWord, mid]
              · intro i hi1 hi2
                simp only [shiftWord, mid, List.getElem_map, List.getElem_drop, List.getElem_take]
                have := hmid_gt1 i (by simp [hwlen] at hi1; omega)
                omega
            rw [heq_sub, occurs_shiftWord perm_3412]
            exact hocc
          rw [occurs_iff_strictMono perm_3412] at hsh ⊢
          rcases hsh with ⟨f, hmono, hord⟩
          refine ⟨fun i => ⟨1 + (f i).val, by have := (f i).isLt; simp [hwlen] at this; omega⟩,
            fun i j hij => by have := hmono hij; change 1 + (f i).val < 1 + (f j).val; omega,
            fun i j hij => ?_⟩
          have h := hord i j hij
          simp only [Fin.getElem_fin, List.getElem_drop, List.getElem_take] at h ⊢
          exact h
        obtain ⟨σ, hσ_sz, hσ_w⟩ := ih (a - 2) (by omega) mid hmid_perm hmid_inv hmid_avoid
        refine ⟨MBlock.wrap σ :: bs_rest, ?_, ?_⟩
        · rw [lsize_cons, bsize]; change lsize σ + 2 + lsize bs_rest = m + 1; omega
        · rw [lWord_cons, hw_split]
          have hb_sz : bsize (MBlock.wrap σ) = a := by rw [bsize]; change lsize σ + 2 = a; omega
          rw [hb_sz]
          congr 1
          rw [bWord]
          change (((lsize σ + 2) :: shiftWord 1 (lWord σ)) ++ [1]) = w.take a
          have ha_eq : lsize σ + 2 = a := by omega
          rw [ha_eq]
          apply List.ext_getElem
          · simp [shiftWord, lWord_length, hσ_sz, hwlen]; omega
          · intro i hi1 hi2
            simp only [List.getElem_take]
            by_cases hi0 : i = 0
            · subst hi0; rfl
            · by_cases hilast : i = a - 1
              · subst hilast
                rw [hwa]
                rw [List.getElem_append_right (by simp [shiftWord, lWord_length, hσ_sz]; omega)]
                simp [shiftWord, lWord_length, hσ_sz]
              · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
                have hklt : k < a - 2 := by simp [hwlen] at hi2; omega
                rw [List.getElem_append_left (by simp [shiftWord, lWord_length, hσ_sz]; omega)]
                simp only [hk, List.getElem_cons_succ, shiftWord, List.getElem_map]
                simp only [hσ_w]
                simp only [mid, List.getElem_map, List.getElem_drop, List.getElem_take]
                have h1 := hmid_gt1 k hklt
                have hidx : 1 + k = k.succ := by omega
                have : w[1 + k]'(by omega) = w[k.succ]'(by omega) := by simp [hidx]
                omega


-- ============================================================
-- Stage 3: MBlock decomposition & all 22 Table 3 involution classes
-- ============================================================

def avMList (pat : List ℕ) (n : ℕ) : Set (List MBlock) :=
  {bs | lsize bs = n ∧ ¬ occurs pat (lWord bs)}

lemma perm_range'_finite (n : ℕ) : {w : List ℕ | w.Perm (List.range' 1 n)}.Finite := by
  let enc : (Fin n → Fin (n + 1)) → List ℕ := fun f => List.ofFn (fun i => (f i).val)
  refine ((Finset.univ : Finset (Fin n → Fin (n + 1))).image enc).finite_toSet.subset ?_
  intro w hw
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
  have hlen : w.length = n := by have := hw.length_eq; simpa using this
  refine ⟨fun i => ⟨w[i.val]'(by omega), by
    have hbd := (perm_mem_bounds hw (w[i.val]'(by omega)) (List.getElem_mem (by omega))).2; omega⟩, ?_⟩
  apply List.ext_getElem
  · simp [enc, hlen]
  · intro i hi1 hi2
    simp [enc]

lemma avMList_finite (pat : List ℕ) (n : ℕ) : (avMList pat n).Finite := by
  refine Set.Finite.of_finite_image (f := lWord) ?_ lWord_injective.injOn
  refine (perm_range'_finite n).subset ?_
  rintro w ⟨bs, ⟨hsz, _⟩, rfl⟩
  simpa [hsz] using lWord_perm bs

lemma involutionAvoiders_ncard_eq_avMList (pat : List ℕ) (n : ℕ) :
    (involutionAvoiders n pat).ncard = (avMList pat n).ncard := by
  have himg : lWord '' (avMList pat n) = involutionAvoiders n pat := by
    ext w
    constructor
    · rintro ⟨bs, ⟨hsz, hav⟩, rfl⟩
      refine ⟨?_, ?_, lWord_avoids_3412 bs, hav⟩
      · simpa [hsz] using lWord_perm bs
      · intro i hi
        exact lWord_inv bs i (by rw [lWord_length, hsz]; exact hi)
    · rintro ⟨hperm, hinv, h3412, hav⟩
      have hwlen : w.length = n := by have := hperm.length_eq; simpa using this
      have hinv' : isInvWord w := fun i hi => hinv i (by omega)
      obtain ⟨bs, hsz, rfl⟩ := lWord_surjective n w hperm hinv' h3412
      exact ⟨bs, ⟨hsz, hav⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ lWord_injective]

lemma avMList_zero (pat : List ℕ) (hpat : pat ≠ []) : (avMList pat 0).ncard = 1 := by
  have heq : avMList pat 0 = {[]} := by
    ext bs
    constructor
    · rintro ⟨hsz, _⟩
      cases bs with
      | nil => rfl
      | cons b t =>
        have := bsize_pos b
        rw [lsize_cons] at hsz; omega
    · rintro rfl
      refine ⟨rfl, ?_⟩
      rintro ⟨vals, _, hmem, hsub⟩
      cases hpat_eq : pat with
      | nil => exact hpat hpat_eq
      | cons x xs =>
        rw [hpat_eq] at hsub
        simp [lWord, concatOsum] at hsub
  rw [heq, Set.ncard_singleton]

lemma avMList_rc_eq {n k : ℕ} {pat : List ℕ} (hpat : pat.Perm (List.range' 1 k)) :
    (avMList (rcWord k pat) n).ncard = (avMList pat n).ncard := by
  rw [← involutionAvoiders_ncard_eq_avMList, ← involutionAvoiders_ncard_eq_avMList]
  exact inv_card_rc hpat

lemma avMList_inv_eq {n k : ℕ} {pat patInv : List ℕ}
    (hpat : pat.Perm (List.range' 1 k))
    (hpatInv : patInv.Perm (List.range' 1 k))
    (hdual : ∀ i : Fin pat.length, patInv[pat[i] - 1]'(by
      have := perm_mem_bounds hpat pat[i] (List.getElem_mem i.isLt)
      have hl : patInv.length = k := by simpa using hpatInv.length_eq
      omega) = i.val + 1) :
    (avMList patInv n).ncard = (avMList pat n).ncard := by
  rw [← involutionAvoiders_ncard_eq_avMList, ← involutionAvoiders_ncard_eq_avMList]
  exact inv_card_invPerm hpat hpatInv hdual

lemma finite_biUnion_finset {α β : Type*} [DecidableEq α] (s : Finset α) (f : α → Set β)
    (hf : ∀ x ∈ s, (f x).Finite) : (⋃ x ∈ (s : Set α), f x).Finite := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert]
    exact (hf a (Finset.mem_insert_self a t)).union
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

lemma ncard_biUnion_finset {α β : Type*} [DecidableEq α] (s : Finset α) (f : α → Set β)
    (hf : ∀ x ∈ s, (f x).Finite)
    (hd : Set.PairwiseDisjoint (s : Set α) f) :
    (⋃ x ∈ (s : Set α), f x).ncard = ∑ x ∈ s, (f x).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ x ∈ (t : Set α), f x) := by
      rw [Set.disjoint_iUnion₂_right]
      intro x hx
      exact hd (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
        (fun h => ha (h ▸ hx))
    have hfin_a : (f a).Finite := hf a (Finset.mem_insert_self a t)
    have hfin_t : (⋃ x ∈ (t : Set α), f x).Finite :=
      finite_biUnion_finset t f (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    rw [Set.ncard_union_eq hdisj_a hfin_a hfin_t]
    congr 1
    exact ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
      (hd.subset (Finset.coe_subset.mpr (Finset.subset_insert a t)))

lemma avMList_block_step {n : ℕ} {S : Set (List MBlock)}
    {Q1 : Set (List MBlock)} {P2 Q2 : ℕ → Set (List MBlock)}
    (hQ1 : Q1.Finite)
    (hP2 : ∀ k < n, (P2 k).Finite)
    (hQ2 : ∀ k < n, (Q2 k).Finite)
    (hP2_sz : ∀ k < n, ∀ σ ∈ P2 k, lsize σ = k)
    (hS : ∀ bs : List MBlock, bs ∈ S ↔
      (∃ rest, bs = MBlock.one :: rest ∧ rest ∈ Q1) ∨
      (∃ k < n, ∃ σ rest, bs = MBlock.wrap σ :: rest ∧ σ ∈ P2 k ∧ rest ∈ Q2 (n - 1 - k))) :
    S.ncard = Q1.ncard + ∑ k ∈ Finset.range n, (P2 k).ncard * (Q2 (n - 1 - k)).ncard := by
  let S1 : Set (List MBlock) := (fun rest => MBlock.one :: rest) '' Q1
  let Sk : ℕ → Set (List MBlock) := fun k =>
    (fun p : List MBlock × List MBlock => MBlock.wrap p.1 :: p.2) '' (P2 k ×ˢ Q2 (n - 1 - k))
  let S2 : Set (List MBlock) := ⋃ k ∈ (Finset.range n : Set ℕ), Sk k
  have hS_eq : S = S1 ∪ S2 := by
    ext bs
    rw [hS]
    simp only [Set.mem_union, Set.mem_image, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range,
               Set.mem_prod, Prod.exists, S1, S2, Sk]
    constructor
    · rintro (⟨rest, rfl, hr⟩ | ⟨k, hk, σ, rest, rfl, hσ, hr⟩)
      · exact Or.inl ⟨rest, hr, rfl⟩
      · exact Or.inr ⟨k, hk, σ, rest, ⟨hσ, hr⟩, rfl⟩
    · rintro (⟨rest, hr, rfl⟩ | ⟨k, hk, σ, rest, ⟨hσ, hr⟩, rfl⟩)
      · exact Or.inl ⟨rest, rfl, hr⟩
      · exact Or.inr ⟨k, hk, σ, rest, rfl, hσ, hr⟩
  have hS1_fin : S1.Finite := hQ1.image _
  have hSk_fin : ∀ k ∈ Finset.range n, (Sk k).Finite := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact ((hP2 k hk).prod (hQ2 (n - 1 - k) (by omega))).image _
  have hS2_fin : S2.Finite := finite_biUnion_finset (Finset.range n) Sk hSk_fin
  have hdisj12 : Disjoint S1 S2 := by
    rw [Set.disjoint_left]
    rintro bs ⟨rest, _, rfl⟩ hbs2
    simp only [Set.mem_iUnion, Set.mem_image, S2, Sk] at hbs2
    rcases hbs2 with ⟨_, _, ⟨_, _⟩, _, heq⟩
    cases heq
  have hdisj_k : Set.PairwiseDisjoint (Finset.range n : Set ℕ) Sk := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    change Disjoint (Sk k₁) (Sk k₂)
    rw [Set.disjoint_left]
    rintro bs ⟨⟨σ₁, r₁⟩, ⟨hσ₁, _⟩, rfl⟩ ⟨⟨σ₂, r₂⟩, ⟨hσ₂, _⟩, heq⟩
    have hσeq : σ₁ = σ₂ := by injection heq with hb _; injection hb with hσ; exact hσ.symm
    have h1 := hP2_sz k₁ hk₁ σ₁ hσ₁
    have h2 := hP2_sz k₂ hk₂ σ₂ hσ₂
    rw [hσeq] at h1; exact hne (h1.symm.trans h2)
  have hS1_card : S1.ncard = Q1.ncard :=
    Set.ncard_image_of_injective Q1 (fun a b h => by injection h)
  have hSk_card : ∀ k ∈ Finset.range n, (Sk k).ncard = (P2 k).ncard * (Q2 (n - 1 - k)).ncard := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hinj : Function.Injective (fun p : List MBlock × List MBlock => MBlock.wrap p.1 :: p.2) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h1 : MBlock.wrap a₁ = MBlock.wrap a₂ := by injection h
      have h2 : b₁ = b₂ := by injection h
      have h1' : a₁ = a₂ := by injection h1
      exact Prod.ext h1' h2
    rw [Set.ncard_image_of_injective _ hinj]
    exact Set.ncard_prod
  rw [hS_eq, Set.ncard_union_eq hdisj12 hS1_fin hS2_fin, hS1_card,
      ncard_biUnion_finset (Finset.range n) Sk hSk_fin hdisj_k]
  congr 1
  exact Finset.sum_congr rfl hSk_card

/-! numnumnum Reusable pattern-avoidance transfer lemmas on lWord / bWord -/

lemma occurs_lWord_cons_of_indecomp {k : ℕ} {pat : List ℕ}
    (hpat : pat.Perm (List.range' 1 k)) (hind : isSumIndecomp pat)
    (b : MBlock) (rest : List MBlock) :
    occurs pat (lWord (b :: rest)) ↔ occurs pat (bWord b) ∨ occurs pat (lWord rest) := by
  rw [lWord_cons, ← bWord_length b]
  exact occurs_osum_of_indecomp hpat hind
    (fun x hx => by rw [bWord_length b]; exact (perm_mem_bounds (bWord_perm b) x hx).2)
    (fun x hx => (perm_mem_bounds (lWord_perm rest) x hx).1)

lemma occurs_sublist_of_shift {k d : ℕ} {pat u v : List ℕ}
    (hpat : pat.Perm (List.range' 1 k)) (hu : occurs pat u) :
    occurs pat (u ++ shiftWord d v) := by
  rw [occurs_iff_strictMono hpat] at hu ⊢
  rcases hu with ⟨f, hmono, hord⟩
  refine ⟨fun i => ⟨(f i).val, by have := (f i).isLt; simp; omega⟩,
    fun i j hij => hmono hij, fun i j hij => ?_⟩
  have h := hord i j hij
  simp only [Fin.getElem_fin] at h ⊢
  rw [List.getElem_append_left (f i).isLt, List.getElem_append_left (f j).isLt]
  exact h

lemma occurs_of_shift_suffix {k d : ℕ} {pat u v : List ℕ}
    (hpat : pat.Perm (List.range' 1 k)) (hv : occurs pat v) :
    occurs pat (u ++ shiftWord d v) := by
  rw [← occurs_shiftWord (d := d) hpat, occurs_iff_strictMono hpat] at hv
  rw [occurs_iff_strictMono hpat]
  rcases hv with ⟨g, hmono, hord⟩
  refine ⟨fun i => ⟨u.length + (g i).val, by rw [List.length_append]; exact Nat.add_lt_add_left (g i).isLt u.length⟩,
    fun i j hij => by have := hmono hij; change u.length + (g i).val < u.length + (g j).val; omega,
    fun i j hij => ?_⟩
  have h := hord i j hij
  simp only [Fin.getElem_fin] at h ⊢
  rw [List.getElem_append_right (Nat.le_add_right _ _), List.getElem_append_right (Nat.le_add_right _ _)]
  simpa only [Nat.add_sub_cancel_left] using h

lemma not_split_of_sumIndecomp {k : ℕ} {τ u v : List ℕ}
    (hτ : τ.Perm (List.range' 1 k)) (hτ_ind : isSumIndecomp τ) (hk : 1 ≤ k)
    (hu : ∀ x ∈ u, x ≤ u.length) (hv : ∀ x ∈ v, 1 ≤ x)
    (g : Fin τ.length → Fin (u ++ shiftWord u.length v).length)
    (hmono : StrictMono g)
    (hord : ∀ i j : Fin τ.length, τ[i] < τ[j] →
      (u ++ shiftWord u.length v)[g i] < (u ++ shiftWord u.length v)[g j])
    (h0 : (g ⟨0, by have := hτ.length_eq; simp at this; omega⟩).val < u.length)
    (hlast : u.length ≤ (g ⟨k - 1, by have := hτ.length_eq; simp at this; omega⟩).val) :
    False := by
  have hτlen : τ.length = k := by have := hτ.length_eq; simpa using this
  let S : Finset (Fin τ.length) := Finset.univ.filter (fun a => (g a).val < u.length)
  have h0_mem : (⟨0, by omega⟩ : Fin τ.length) ∈ S := by simp [S, h0]
  have hlast_not : (⟨k - 1, by omega⟩ : Fin τ.length) ∉ S := by simp [S, hlast]
  have hr_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨_, h0_mem⟩
  have hr_lt : S.card < τ.length := by
    have hss : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun heq => hlast_not (heq ▸ Finset.mem_univ _)⟩
    have := Finset.card_lt_card hss
    simpa using this
  have hdown : ∀ a ∈ S, ∀ c : Fin τ.length, c ≤ a → c ∈ S := by
    intro a ha c hca
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have := Fin.le_iff_val_le_val.mp (hmono.monotone hca)
    omega
  have hS_eq : ∀ a : Fin τ.length, a ∈ S ↔ a.val < S.card := by
    intro a
    constructor
    · intro ha
      have hsub : Finset.univ.filter (fun c : Fin τ.length => c.val ≤ a.val) ⊆ S :=
        fun c hc => hdown a ha c (Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hc).2)
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter (fun c : Fin τ.length => c.val ≤ a.val)).card = a.val + 1 := by
        have himg : (Finset.univ.filter (fun c : Fin τ.length => c.val ≤ a.val)) =
            (Finset.range (a.val + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hc; exact ⟨c.val, by omega, Fin.ext rfl⟩
          · rintro ⟨x, hx, rfl⟩; dsimp; omega
        rw [himg, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
      omega
    · intro ha
      by_contra hnot
      have hsub : S ⊆ Finset.univ.filter (fun c : Fin τ.length => c.val < a.val) := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hnot (hdown c hc a (Fin.le_iff_val_le_val.mpr (by omega)))
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter (fun c : Fin τ.length => c.val < a.val)).card = a.val := by
        have himg : (Finset.univ.filter (fun c : Fin τ.length => c.val < a.val)) =
            (Finset.range a.val).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hc; exact ⟨c.val, hc, Fin.ext rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact hx
        rw [himg, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
      omega
  have hlt_all : ∀ x ∈ S, ∀ y ∉ S, τ[x] < τ[y] := by
    intro x hx y hy
    have hxlt : (g x).val < u.length := (Finset.mem_filter.mp hx).2
    have hyge : u.length ≤ (g y).val := by simp [S] at hy; omega
    by_contra hge
    push Not at hge
    have hne : τ[x] ≠ τ[y] := by
      intro heq
      have hnod : τ.Nodup := hτ.nodup_iff.mpr List.nodup_range'
      have : x = y := List.nodup_iff_injective_getElem.mp hnod heq
      subst this; omega
    have hba := hord y x (by omega)
    simp only [Fin.getElem_fin] at hba
    rw [List.getElem_append_left hxlt, List.getElem_append_right hyge] at hba
    have h1 := hu _ (List.getElem_mem hxlt)
    have h2 : u.length < (shiftWord u.length v)[(g y).val - u.length]'(by
        have := (g y).isLt; simp at this ⊢; omega) := by
      simp only [shiftWord, List.getElem_map]
      have hgy : (g y).val - u.length < v.length := by have := (g y).isLt; simp only [List.length_append, shiftWord, List.length_map] at this; omega
      have := hv (v[(g y).val - u.length]'hgy) (List.getElem_mem hgy)
      omega
    omega
  obtain ⟨a, ha_lt, ha_gt⟩ := hτ_ind S.card hr_pos hr_lt
  have haS : a ∈ S := (hS_eq a).mpr ha_lt
  have himg_sub : Finset.Icc 1 S.card ⊆ (S.erase a).image (fun x : Fin τ.length => τ[x]) := by
    intro w hw
    rw [Finset.mem_Icc] at hw
    have hw_mem : w ∈ τ := hτ.symm.subset (List.mem_range'.mpr ⟨w - 1, by omega, by omega⟩)
    rcases List.mem_iff_getElem.mp hw_mem with ⟨idx, hidx, hval⟩
    let x : Fin τ.length := ⟨idx, hidx⟩
    have hxS : x ∈ S := by
      by_contra hxnot
      have := hlt_all a haS x hxnot
      change τ[a] < τ[idx] at this
      omega
    have hxa : x ≠ a := by
      intro heq; have hidx_eq : idx = a.val := congrArg Fin.val heq
      have : τ[a] = w := by simp only [Fin.getElem_fin, ← hidx_eq, hval]
      omega
    exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxa, hxS⟩, hval⟩
  have hcard1 := Finset.card_le_card himg_sub
  have hcard2 := Finset.card_image_le (f := fun x : Fin τ.length => τ[x]) (s := S.erase a)
  have hcard3 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem haS
  rw [Nat.card_Icc] at hcard1
  omega

lemma occurs_lWord_cons_one_oplus {k : ℕ} {τ : List ℕ}
    (hτ : τ.Perm (List.range' 1 k)) (hτ_ind : isSumIndecomp τ) (hk : 1 ≤ k)
    (b : MBlock) (rest : List MBlock) :
    occurs (1 :: shiftWord 1 τ) (lWord (b :: rest)) ↔
      occurs (1 :: shiftWord 1 τ) (bWord b) ∨ occurs τ (lWord rest) := by
  have hpat : (1 :: shiftWord 1 τ).Perm (List.range' 1 (k + 1)) := by
    have hsh : (shiftWord 1 τ).Perm (List.range' 2 k) := by simpa using shiftWord_perm 1 k hτ
    have hr : List.range' 1 (k + 1) = 1 :: List.range' 2 k := rfl
    rw [hr]; exact List.Perm.cons 1 hsh
  have hτlen : τ.length = k := by have := hτ.length_eq; simpa using this
  have hpatlen : (1 :: shiftWord 1 τ).length = k + 1 := by simp [shiftWord, hτlen]
  set u := bWord b
  set v := lWord rest
  have hulen : u.length = bsize b := bWord_length b
  constructor
  · intro hocc
    rw [lWord_cons, ← hulen] at hocc
    rw [occurs_iff_strictMono hpat] at hocc
    rcases hocc with ⟨f, hmono, hord⟩
    by_cases hlast : (f ⟨k, by omega⟩).val < u.length
    · left
      rw [occurs_iff_strictMono hpat]
      have hall : ∀ i : Fin (1 :: shiftWord 1 τ).length, (f i).val < u.length := by
        intro i
        have := Fin.le_iff_val_le_val.mp (hmono.monotone
          (show i ≤ (⟨k, by omega⟩ : Fin (1 :: shiftWord 1 τ).length) by change i.val ≤ k; omega))
        omega
      refine ⟨fun i => ⟨(f i).val, hall i⟩, fun i j hij => hmono hij, fun i j hij => ?_⟩
      have h := hord i j hij
      simp only [Fin.getElem_fin] at h ⊢
      rw [List.getElem_append_left (hall i), List.getElem_append_left (hall j)] at h
      exact h
    · right
      have h1_ge : u.length ≤ (f ⟨1, by omega⟩).val := by
        by_contra hlt; push Not at hlt
        let g : Fin τ.length → Fin (u ++ shiftWord u.length v).length :=
          fun i => f ⟨i.val + 1, by have := i.isLt; omega⟩
        exact not_split_of_sumIndecomp hτ hτ_ind hk
          (fun x hx => by rw [hulen]; exact (perm_mem_bounds (bWord_perm b) x hx).2)
          (fun x hx => (perm_mem_bounds (lWord_perm rest) x hx).1)
          g
          (fun i j hij => hmono (show (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin _) < ⟨j.val + 1, by have := j.isLt; omega⟩ by
            change i.val + 1 < j.val + 1; exact Nat.add_lt_add_right hij 1))
          (fun i j hij => hord _ _ (by simp only [Fin.getElem_fin, List.getElem_cons_succ, shiftWord, List.getElem_map] at hij ⊢; omega))
          hlt (by
            have heq : k - 1 + 1 = k := by omega
            have : (⟨k - 1 + 1, by omega⟩ : Fin (1 :: shiftWord 1 τ).length) = ⟨k, by omega⟩ := Fin.ext heq
            show u.length ≤ (f ⟨k - 1 + 1, by omega⟩).val
            rw [this]; omega)
      rw [← occurs_shiftWord (d := u.length) hτ, occurs_iff_strictMono hτ]
      have hge_all : ∀ i : Fin τ.length, u.length ≤ (f ⟨i.val + 1, by have := i.isLt; omega⟩).val := by
        intro i
        have := Fin.le_iff_val_le_val.mp (hmono.monotone
          (show (⟨1, by omega⟩ : Fin (1 :: shiftWord 1 τ).length) ≤ ⟨i.val + 1, by have := i.isLt; omega⟩ by
            change 1 ≤ i.val + 1; omega))
        omega
      refine ⟨fun i => ⟨(f ⟨i.val + 1, by have := i.isLt; omega⟩).val - u.length, by
        have h1 := (f ⟨i.val + 1, by have := i.isLt; omega⟩).isLt; have h2 := hge_all i; simp only [u, v, List.length_append, shiftWord, List.length_map] at h1 h2 ⊢; omega⟩,
        fun i j hij => by
          have hi := hge_all i
          have hlt := hmono (show (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin _) < ⟨j.val + 1, by have := j.isLt; omega⟩ by
            change i.val + 1 < j.val + 1; exact Nat.add_lt_add_right hij 1)
          change _ - u.length < _ - u.length; omega,
        fun i j hij => ?_⟩
      have h := hord ⟨i.val + 1, by have := i.isLt; omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩
        (by simp only [Fin.getElem_fin, List.getElem_cons_succ, shiftWord, List.getElem_map] at hij ⊢; omega)
      simp only [Fin.getElem_fin] at h ⊢
      rw [List.getElem_append_right (hge_all i), List.getElem_append_right (hge_all j)] at h
      exact h
  · rintro (hb | hrest)
    · rw [lWord_cons]; exact occurs_sublist_of_shift hpat hb
    · rw [lWord_cons, ← hulen]
      rw [← occurs_shiftWord (d := u.length) hτ, occurs_iff_strictMono hτ] at hrest
      rw [occurs_iff_strictMono hpat]
      rcases hrest with ⟨g, hmono, hord⟩
      have hupos : 0 < u.length := by rw [hulen]; exact bsize_pos b
      refine ⟨fun i => if hi : i.val = 0 then ⟨0, by rw [List.length_append]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_add_right u.length _)⟩
        else ⟨u.length + (g ⟨i.val - 1, by have := i.isLt; omega⟩).val, by
          rw [List.length_append]; exact Nat.add_lt_add_left (g ⟨i.val - 1, by have := i.isLt; omega⟩).isLt u.length⟩, ?_, ?_⟩
      · intro i j hij
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := by have := Fin.lt_def.mp hij; omega
          simp only [hi, hj, ↓reduceDIte]; change 0 < u.length + _; omega
        · have hj : j.val ≠ 0 := by have := Fin.lt_def.mp hij; omega
          simp only [hi, hj, ↓reduceDIte]
          have hlt := hmono (show (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin τ.length) <
            ⟨j.val - 1, by have := j.isLt; omega⟩ by
            change i.val - 1 < j.val - 1; have := Fin.lt_def.mp hij; omega)
          change u.length + _ < u.length + _; omega
      · intro i j hij
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := by intro hj0; have : i = j := Fin.ext (by omega); subst this; omega
          simp only [hi, hj, ↓reduceDIte, Fin.getElem_fin]
          rw [List.getElem_append_left hupos, List.getElem_append_right (Nat.le_add_right _ _)]
          have h1 : u[0]'hupos ≤ u.length := by rw [hulen]; exact (perm_mem_bounds (bWord_perm b) _ (List.getElem_mem hupos)).2
          have h2 : u.length < (shiftWord u.length v)[(u.length + (g ⟨j.val - 1, by have := j.isLt; omega⟩).val) - u.length]'(by
              have := (g ⟨j.val - 1, by have := j.isLt; omega⟩).isLt; simp only [shiftWord, List.length_map] at this ⊢; omega) := by
            simp only [shiftWord, List.getElem_map]
            have hidx_v : u.length + (g ⟨j.val - 1, by have := j.isLt; omega⟩).val - u.length < v.length := by have := (g ⟨j.val - 1, by have := j.isLt; omega⟩).isLt; simp only [shiftWord, List.length_map] at this; omega
            have := (perm_mem_bounds (lWord_perm rest) v[u.length + (g ⟨j.val - 1, by have := j.isLt; omega⟩).val - u.length] (List.getElem_mem hidx_v)).1; omega
          exact lt_of_le_of_lt h1 h2
        · by_cases hj : j.val = 0
          · exfalso
            have hi' : 1 ≤ (1 :: shiftWord 1 τ)[i] := (perm_mem_bounds hpat _ (List.getElem_mem i.isLt)).1
            have hj' : (1 :: shiftWord 1 τ)[j] = 1 := by simp [Fin.getElem_fin, hj]
            omega
          · simp only [hi, hj, ↓reduceDIte, Fin.getElem_fin]
            rw [List.getElem_append_right (Nat.le_add_right _ _), List.getElem_append_right (Nat.le_add_right _ _)]
            have hij_τ : τ[(⟨i.val - 1, by have := i.isLt; omega⟩ : Fin τ.length)] < τ[(⟨j.val - 1, by have := j.isLt; omega⟩ : Fin τ.length)] := by
              have h1 : (1 :: shiftWord 1 τ)[i.val] = τ[i.val - 1]'(by have := i.isLt; omega) + 1 := by
                obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi
                simp only [hi', Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map, Nat.add_sub_cancel]
              have h2 : (1 :: shiftWord 1 τ)[j.val] = τ[j.val - 1]'(by have := j.isLt; omega) + 1 := by
                obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj
                simp only [hj', Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map, Nat.add_sub_cancel]
              simp only [Fin.getElem_fin] at hij ⊢; rw [h1, h2] at hij; omega
            have h := hord ⟨i.val - 1, by have := i.isLt; omega⟩ ⟨j.val - 1, by have := j.isLt; omega⟩ hij_τ
            simpa [Fin.getElem_fin] using h

lemma occurs_lWord_cons_two_one_oplus_one {k : ℕ} {τ : List ℕ}
    (hτ : τ.Perm (List.range' 1 k)) (rest : List MBlock) :
    occurs (2 :: 1 :: shiftWord 2 τ) (lWord (MBlock.one :: rest)) ↔
      occurs (2 :: 1 :: shiftWord 2 τ) (lWord rest) := by
  have hpat : (2 :: 1 :: shiftWord 2 τ).Perm (List.range' 1 (k + 2)) := by
    have hsh : (shiftWord 2 τ).Perm (List.range' 3 k) := by simpa using shiftWord_perm 2 k hτ
    have hr : List.range' 1 (k + 2) = 1 :: 2 :: List.range' 3 k := rfl
    rw [hr]
    exact (List.Perm.swap 1 2 _).trans (List.Perm.cons 1 (List.Perm.cons 2 hsh))
  constructor
  · intro hocc
    rw [lWord_cons, bWord, bsize, List.singleton_append] at hocc
    rw [occurs_iff_strictMono hpat] at hocc
    rcases hocc with ⟨f, hmono, hord⟩
    have hf0 : 0 < (f ⟨0, by simp⟩).val := by
      by_contra h0
      have h0eq : (f ⟨0, by simp⟩).val = 0 := by omega
      have hlt := hord ⟨1, by simp⟩ ⟨0, by simp⟩ (by simp [Fin.getElem_fin])
      simp only [Fin.getElem_fin, h0eq, List.getElem_cons_zero] at hlt
      have h01 : (f ⟨0, by simp⟩).val < (f ⟨1, by simp⟩).val :=
        hmono (show (⟨0, by simp⟩ : Fin (2 :: 1 :: shiftWord 2 τ).length) < ⟨1, by simp⟩ by simp [Fin.lt_def])
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (f ⟨1, by simp⟩).val ≠ 0)
      have hpos : 1 ≤ (1 :: shiftWord 1 (lWord rest))[(f ⟨1, by simp⟩).val] := by
        have hperm1 : (1 :: shiftWord 1 (lWord rest)).Perm (List.range' 1 (lsize rest + 1)) := by
          have h := lWord_perm (MBlock.one :: rest)
          rw [lWord_cons, bWord, bsize, List.singleton_append, lsize_cons, bsize, Nat.add_comm] at h
          exact h
        exact (perm_mem_bounds hperm1 _ (List.getElem_mem _)).1
      omega
    rw [← occurs_shiftWord (d := 1) hpat, occurs_iff_strictMono hpat]
    have hall : ∀ i : Fin (2 :: 1 :: shiftWord 2 τ).length, 1 ≤ (f i).val := by
      intro i
      have := Fin.le_iff_val_le_val.mp (hmono.monotone (show (⟨0, by simp⟩ : Fin _) ≤ i by exact Nat.zero_le _))
      omega
    refine ⟨fun i => ⟨(f i).val - 1, by have hi1 := (f i).isLt; have hi2 := hall i; simp only [List.length_cons] at hi1; omega⟩,
      fun i j hij => by have := hmono hij; have := hall i; have := hall j; change _ - 1 < _ - 1; omega,
      fun i j hij => ?_⟩
    have h := hord i j hij
    have hget : ∀ a : Fin (2 :: 1 :: shiftWord 2 τ).length,
        (1 :: shiftWord 1 (lWord rest))[f a] = (shiftWord 1 (lWord rest))[(f a).val - 1]'(by
          have ha1 := (f a).isLt; have ha2 := hall a; simp only [List.length_cons] at ha1; omega) := by
      intro a
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hall a; omega : (f a).val ≠ 0)
      simp [Fin.getElem_fin, hm]
    rw [hget i, hget j] at h
    exact h
  · intro hocc
    rw [lWord_cons]
    exact occurs_of_shift_suffix hpat hocc

lemma occurs_lWord_cons_two_one_oplus_wrap {k : ℕ} {τ : List ℕ}
    (hτ : τ.Perm (List.range' 1 k)) (hτ_ind : isSumIndecomp τ) (hk : 1 ≤ k)
    (σ rest : List MBlock) :
    occurs (2 :: 1 :: shiftWord 2 τ) (lWord (MBlock.wrap σ :: rest)) ↔
      occurs (2 :: 1 :: shiftWord 2 τ) (bWord (MBlock.wrap σ)) ∨ occurs τ (lWord rest) := by
  have hpat : (2 :: 1 :: shiftWord 2 τ).Perm (List.range' 1 (k + 2)) := by
    have hsh : (shiftWord 2 τ).Perm (List.range' 3 k) := by simpa using shiftWord_perm 2 k hτ
    have hr : List.range' 1 (k + 2) = 1 :: 2 :: List.range' 3 k := rfl
    rw [hr]
    exact (List.Perm.swap 1 2 _).trans (List.Perm.cons 1 (List.Perm.cons 2 hsh))
  have hτlen : τ.length = k := by have := hτ.length_eq; simpa using this
  have hpatlen : (2 :: 1 :: shiftWord 2 τ).length = k + 2 := by simp [shiftWord, hτlen]
  set u := bWord (MBlock.wrap σ)
  set v := lWord rest
  have hulen : u.length = lsize σ + 2 := by rw [show u = bWord (MBlock.wrap σ) from rfl, bWord_length, bsize]; rfl
  have hulen_eq : u.length = bsize (MBlock.wrap σ) := bWord_length (MBlock.wrap σ)
  constructor
  · intro hocc
    rw [lWord_cons, ← hulen_eq] at hocc
    rw [occurs_iff_strictMono hpat] at hocc
    rcases hocc with ⟨f, hmono, hord⟩
    by_cases hlast : (f ⟨k + 1, by omega⟩).val < u.length
    · left
      rw [occurs_iff_strictMono hpat]
      have hall : ∀ i : Fin (2 :: 1 :: shiftWord 2 τ).length, (f i).val < u.length := by
        intro i
        have := Fin.le_iff_val_le_val.mp (hmono.monotone
          (show i ≤ (⟨k + 1, by omega⟩ : Fin (2 :: 1 :: shiftWord 2 τ).length) by change i.val ≤ k + 1; omega))
        omega
      refine ⟨fun i => ⟨(f i).val, hall i⟩, fun i j hij => hmono hij, fun i j hij => ?_⟩
      have h := hord i j hij
      simp only [Fin.getElem_fin] at h ⊢
      rw [List.getElem_append_left (hall i), List.getElem_append_left (hall j)] at h
      exact h
    · right
      have h2_ge : u.length ≤ (f ⟨2, by omega⟩).val := by
        by_contra hlt; push Not at hlt
        let g : Fin τ.length → Fin (u ++ shiftWord u.length v).length :=
          fun i => f ⟨i.val + 2, by have := i.isLt; omega⟩
        exact not_split_of_sumIndecomp hτ hτ_ind hk
          (fun x hx => by rw [hulen_eq]; exact (perm_mem_bounds (bWord_perm (MBlock.wrap σ)) x hx).2)
          (fun x hx => (perm_mem_bounds (lWord_perm rest) x hx).1)
          g
          (fun i j hij => hmono (show (⟨i.val + 2, by have := i.isLt; omega⟩ : Fin _) < ⟨j.val + 2, by have := j.isLt; omega⟩ by
            change i.val + 2 < j.val + 2; exact Nat.add_lt_add_right hij 2))
          (fun i j hij => hord _ _ (by simp only [Fin.getElem_fin, List.getElem_cons_succ, shiftWord, List.getElem_map] at hij ⊢; omega))
          hlt (by
            have heq : k - 1 + 2 = k + 1 := by omega
            have : (⟨k - 1 + 2, by omega⟩ : Fin (2 :: 1 :: shiftWord 2 τ).length) = ⟨k + 1, by omega⟩ := Fin.ext heq
            show u.length ≤ (f ⟨k - 1 + 2, by omega⟩).val
            rw [this]; omega)
      rw [← occurs_shiftWord (d := u.length) hτ, occurs_iff_strictMono hτ]
      have hge_all : ∀ i : Fin τ.length, u.length ≤ (f ⟨i.val + 2, by have := i.isLt; omega⟩).val := by
        intro i
        have := Fin.le_iff_val_le_val.mp (hmono.monotone
          (show (⟨2, by omega⟩ : Fin (2 :: 1 :: shiftWord 2 τ).length) ≤ ⟨i.val + 2, by have := i.isLt; omega⟩ by
            change 2 ≤ i.val + 2; omega))
        omega
      refine ⟨fun i => ⟨(f ⟨i.val + 2, by have := i.isLt; omega⟩).val - u.length, by
        have h1 := (f ⟨i.val + 2, by have := i.isLt; omega⟩).isLt; have h2 := hge_all i; simp only [u, v, List.length_append, shiftWord, List.length_map] at h1 h2 ⊢; omega⟩,
        fun i j hij => by
          have hi := hge_all i
          have hlt := hmono (show (⟨i.val + 2, by have := i.isLt; omega⟩ : Fin _) < ⟨j.val + 2, by have := j.isLt; omega⟩ by
            change i.val + 2 < j.val + 2; exact Nat.add_lt_add_right hij 2)
          change _ - u.length < _ - u.length; omega,
        fun i j hij => ?_⟩
      have h := hord ⟨i.val + 2, by have := i.isLt; omega⟩ ⟨j.val + 2, by have := j.isLt; omega⟩
        (by simp only [Fin.getElem_fin, List.getElem_cons_succ, shiftWord, List.getElem_map] at hij ⊢; omega)
      simp only [Fin.getElem_fin] at h ⊢
      rw [List.getElem_append_right (hge_all i), List.getElem_append_right (hge_all j)] at h
      exact h
  · rintro (hb | hrest)
    · rw [lWord_cons]; exact occurs_sublist_of_shift hpat hb
    · rw [lWord_cons, ← hulen_eq]
      rw [← occurs_shiftWord (d := u.length) hτ, occurs_iff_strictMono hτ] at hrest
      rw [occurs_iff_strictMono hpat]
      rcases hrest with ⟨g, hmono, hord⟩
      have hu0 : u[0]'(by omega) = lsize σ + 2 := by
        have hlen_w : (bWord (MBlock.wrap σ)).length = lsize σ + 2 := by rw [bWord_length, bsize]; rfl
        show (bWord (MBlock.wrap σ))[0]'(by omega) = lsize σ + 2
        simp only [bWord]; rfl
      have hulast : u[lsize σ + 1]'(by omega) = 1 := by
        have hlen_w : (bWord (MBlock.wrap σ)).length = lsize σ + 2 := by rw [bWord_length, bsize]; rfl
        show (bWord (MBlock.wrap σ))[lsize σ + 1]'(by omega) = 1
        simp only [bWord]
        rw [List.getElem_append_right (by change ((lsize σ + 2) :: shiftWord 1 (lWord σ)).length ≤ lsize σ + 1; simp [shiftWord, lWord_length])]
        simp [shiftWord, lWord_length]
      refine ⟨fun i =>
        if hi0 : i.val = 0 then ⟨0, by rw [List.length_append]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_add_right u.length _)⟩
        else if hi1 : i.val = 1 then ⟨lsize σ + 1, by rw [List.length_append]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_add_right u.length _)⟩
        else ⟨u.length + (g ⟨i.val - 2, by have := i.isLt; omega⟩).val, by
          rw [List.length_append]; exact Nat.add_lt_add_left (g ⟨i.val - 2, by have := i.isLt; omega⟩).isLt u.length⟩, ?_, ?_⟩
      · intro i j hij
        have hij' : i.val < j.val := Fin.lt_def.mp hij
        by_cases hi0 : i.val = 0
        · by_cases hj1 : j.val = 1
          · simp only [hi0, hj1, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega]; change 0 < lsize σ + 1; omega
          · simp only [hi0, hj1, ↓reduceDIte, show j.val ≠ 0 by omega]; change 0 < u.length + _; omega
        · by_cases hi1 : i.val = 1
          · simp only [hi0, hi1, ↓reduceDIte, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
            change lsize σ + 1 < u.length + _; omega
          · simp only [hi0, hi1, ↓reduceDIte, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
            have hlt := hmono (show (⟨i.val - 2, by have := i.isLt; omega⟩ : Fin τ.length) <
              ⟨j.val - 2, by have := j.isLt; omega⟩ by change i.val - 2 < j.val - 2; omega)
            change u.length + _ < u.length + _; omega
      · intro i j hij
        by_cases hi0 : i.val = 0
        · by_cases hj0 : j.val = 0
          · exfalso; have : i = j := Fin.ext (by omega); subst this; omega
          · by_cases hj1 : j.val = 1
            · exfalso
              have h1 : (2 :: 1 :: shiftWord 2 τ)[i] = 2 := by simp [Fin.getElem_fin, hi0]
              have h2 : (2 :: 1 :: shiftWord 2 τ)[j] = 1 := by simp [Fin.getElem_fin, hj1]
              omega
            · simp only [hi0, hj0, hj1, ↓reduceDIte, Fin.getElem_fin]
              rw [List.getElem_append_left (by omega : 0 < u.length), List.getElem_append_right (Nat.le_add_right _ _), hu0]
              have h2 : u.length < (shiftWord u.length v)[(u.length + (g ⟨j.val - 2, by have := j.isLt; omega⟩).val) - u.length]'(by
                  have := (g ⟨j.val - 2, by have := j.isLt; omega⟩).isLt; simp only [shiftWord, List.length_map] at this ⊢; omega) := by
                simp only [shiftWord, List.getElem_map]
                have hidx_v : u.length + (g ⟨j.val - 2, by have := j.isLt; omega⟩).val - u.length < v.length := by have := (g ⟨j.val - 2, by have := j.isLt; omega⟩).isLt; simp only [shiftWord, List.length_map] at this; omega
                have := (perm_mem_bounds (lWord_perm rest) v[u.length + (g ⟨j.val - 2, by have := j.isLt; omega⟩).val - u.length] (List.getElem_mem hidx_v)).1; omega
              exact lt_of_le_of_lt (by omega : lsize σ + 2 ≤ u.length) h2
        · by_cases hi1 : i.val = 1
          · by_cases hj0 : j.val = 0
            · simp only [hi0, hi1, hj0, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte, Fin.getElem_fin]
              rw [List.getElem_append_left (by omega : lsize σ + 1 < u.length), List.getElem_append_left (by omega : 0 < u.length), hulast, hu0]
              omega
            · by_cases hj1 : j.val = 1
              · exfalso; have : i = j := Fin.ext (by omega); subst this; omega
              · simp only [hi0, hi1, hj0, hj1, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte, Fin.getElem_fin]
                rw [List.getElem_append_left (by omega : lsize σ + 1 < u.length), List.getElem_append_right (Nat.le_add_right _ _), hulast]
                have h2 : u.length < (shiftWord u.length v)[(u.length + (g ⟨j.val - 2, by have := j.isLt; omega⟩).val) - u.length]'(by
                    have := (g ⟨j.val - 2, by have := j.isLt; omega⟩).isLt; simp only [shiftWord, List.length_map] at this ⊢; omega) := by
                  simp only [shiftWord, List.getElem_map]
                  have hidx_v : u.length + (g ⟨j.val - 2, by have := j.isLt; omega⟩).val - u.length < v.length := by have := (g ⟨j.val - 2, by have := j.isLt; omega⟩).isLt; simp only [shiftWord, List.length_map] at this; omega
                  have := (perm_mem_bounds (lWord_perm rest) v[u.length + (g ⟨j.val - 2, by have := j.isLt; omega⟩).val - u.length] (List.getElem_mem hidx_v)).1; omega
                exact lt_of_le_of_lt (by omega : 1 ≤ u.length) h2
          · by_cases hj0 : j.val = 0
            · exfalso
              obtain ⟨i1, hi1'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
              obtain ⟨i2, hi2'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i1 ≠ 0)
              have h1 : 3 ≤ (2 :: 1 :: shiftWord 2 τ)[i.val] := by
                simp only [Fin.getElem_fin, hi1', hi2', Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map]
                have hi2_lt : i2 < τ.length := by have := i.isLt; simp only [List.length_cons, shiftWord, List.length_map] at this; omega
                have hbd := (perm_mem_bounds hτ (τ[i2]'hi2_lt) (List.getElem_mem hi2_lt)).1
                have heq : (2 :: 1 :: shiftWord 2 τ)[i.val] = τ[i2]'hi2_lt + 2 := by
                  simp only [Fin.getElem_fin, hi1', hi2', Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map]
                omega
              have h2 : (2 :: 1 :: shiftWord 2 τ)[j.val] = 2 := by simp [hj0]
              simp only [Fin.getElem_fin] at hij; omega
            · by_cases hj1 : j.val = 1
              · exfalso
                obtain ⟨i1, hi1'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
                obtain ⟨i2, hi2'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i1 ≠ 0)
                have h1 : 3 ≤ (2 :: 1 :: shiftWord 2 τ)[i.val] := by
                  simp only [Fin.getElem_fin, hi1', hi2', Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map]
                  have hi2_lt : i2 < τ.length := by have := i.isLt; simp only [List.length_cons, shiftWord, List.length_map] at this; omega
                  have hbd := (perm_mem_bounds hτ (τ[i2]'hi2_lt) (List.getElem_mem hi2_lt)).1
                  have heq : (2 :: 1 :: shiftWord 2 τ)[i.val] = τ[i2]'hi2_lt + 2 := by
                    simp only [Fin.getElem_fin, hi1', hi2', Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map]
                  omega
                have h2 : (2 :: 1 :: shiftWord 2 τ)[j.val] = 1 := by simp [hj1]
                simp only [Fin.getElem_fin] at hij; omega
              · simp only [hi0, hi1, hj0, hj1, ↓reduceDIte, Fin.getElem_fin]
                rw [List.getElem_append_right (Nat.le_add_right _ _), List.getElem_append_right (Nat.le_add_right _ _)]
                have hij_τ : τ[(⟨i.val - 2, by have := i.isLt; omega⟩ : Fin τ.length)] < τ[(⟨j.val - 2, by have := j.isLt; omega⟩ : Fin τ.length)] := by
                  have h1 : (2 :: 1 :: shiftWord 2 τ)[i.val] = τ[i.val - 2]'(by have := i.isLt; omega) + 2 := by
                    obtain ⟨i1, hi1'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
                    obtain ⟨i2, hi2'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i1 ≠ 0)
                    have heq2 : i2.succ.succ - 2 = i2 := by omega
                    simp only [Fin.getElem_fin, hi1', hi2', heq2, Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map]
                  have h2 : (2 :: 1 :: shiftWord 2 τ)[j.val] = τ[j.val - 2]'(by have := j.isLt; omega) + 2 := by
                    obtain ⟨j1, hj1'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
                    obtain ⟨j2, hj2'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j1 ≠ 0)
                    have heq2 : j2.succ.succ - 2 = j2 := by omega
                    simp only [Fin.getElem_fin, hj1', hj2', heq2, Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map]
                  simp only [Fin.getElem_fin] at hij ⊢; rw [h1, h2] at hij; omega
                have h := hord ⟨i.val - 2, by have := i.isLt; omega⟩ ⟨j.val - 2, by have := j.isLt; omega⟩ hij_τ
                simpa [Fin.getElem_fin] using h


/-! numnumnum Pattern transfer through MBlock.wrap -/

lemma occurs_wrap_drop_ends {k : ℕ} {pat : List ℕ}
    (hpat : pat.Perm (List.range' 1 k)) (hk : 2 ≤ k)
    (hfirst : pat[0]'(by have := hpat.length_eq; simp at this; omega) < k)
    (hlast : 1 < pat[k - 1]'(by have := hpat.length_eq; simp at this; omega))
    (σ : List MBlock) :
    occurs pat (bWord (MBlock.wrap σ)) ↔ occurs pat (lWord σ) := by
  have hplen : pat.length = k := by have := hpat.length_eq; simpa using this
  set u := lWord σ
  set w := ((lsize σ + 2) :: shiftWord 1 u) ++ [1]
  have hulen : u.length = lsize σ := lWord_length σ
  have hwlen : w.length = lsize σ + 2 := by simp [w, shiftWord, hulen]
  have hbp : w.Perm (List.range' 1 (lsize σ + 2)) := by
    have h := bWord_perm (MBlock.wrap σ); rw [bWord, bsize] at h; exact h
  rw [bWord]
  change occurs pat w ↔ occurs pat u
  constructor
  · intro hocc
    rw [occurs_iff_strictMono hpat] at hocc
    rcases hocc with ⟨f, hmono, hord⟩
    -- f(0) > 0 since pat[0] < k, so some j has pat[0] < pat[j], whereas w[0] = lsize σ + 2 is max
    have hf0 : 0 < (f ⟨0, by omega⟩).val := by
      by_contra h0
      have h0eq : (f ⟨0, by omega⟩).val = 0 := by omega
      have hmem_k : k ∈ pat := hpat.symm.subset (List.mem_range'.mpr ⟨k - 1, by omega, by omega⟩)
      rcases List.mem_iff_getElem.mp hmem_k with ⟨j, hj, hvalj⟩
      have hlt := hord ⟨0, by omega⟩ ⟨j, hj⟩ (by simp only [Fin.getElem_fin, hvalj]; exact hfirst)
      have hv0 : w[f ⟨0, by omega⟩] = lsize σ + 2 := by simp only [Fin.getElem_fin, h0eq]; rfl
      have hvj : w[f ⟨j, hj⟩] ≤ lsize σ + 2 := (perm_mem_bounds hbp _ (List.getElem_mem _)).2
      omega
    -- f(k-1) < lsize σ + 1 since pat[k-1] > 1, so some j has pat[j] < pat[k-1], whereas w[lsize σ + 1] = 1 is min
    have hflast : (f ⟨k - 1, by omega⟩).val < lsize σ + 1 := by
      by_contra hge
      have hlast_eq : (f ⟨k - 1, by omega⟩).val = lsize σ + 1 := by have := (f ⟨k - 1, by omega⟩).isLt; omega
      have hmem_1 : 1 ∈ pat := hpat.symm.subset (List.mem_range'.mpr ⟨0, by omega, by omega⟩)
      rcases List.mem_iff_getElem.mp hmem_1 with ⟨j, hj, hvalj⟩
      have hlt := hord ⟨j, hj⟩ ⟨k - 1, by omega⟩ (by simp only [Fin.getElem_fin, hvalj]; exact hlast)
      have hvl : w[f ⟨k - 1, by omega⟩] = 1 := by
        simp only [Fin.getElem_fin, hlast_eq, w]
        rw [List.getElem_append_right (by simp [shiftWord, hulen])]
        simp [shiftWord, hulen]
      have hvj : 1 ≤ w[f ⟨j, hj⟩] := (perm_mem_bounds hbp _ (List.getElem_mem _)).1
      omega
    rw [occurs_iff_strictMono hpat]
    have hmid : ∀ i : Fin pat.length, 1 ≤ (f i).val ∧ (f i).val ≤ lsize σ := by
      intro i
      have h1 := Fin.le_iff_val_le_val.mp (hmono.monotone (show (⟨0, by omega⟩ : Fin pat.length) ≤ i by exact Nat.zero_le _))
      have h2 := Fin.le_iff_val_le_val.mp (hmono.monotone (show i ≤ (⟨k - 1, by omega⟩ : Fin pat.length) by change i.val ≤ k - 1; omega))
      omega
    refine ⟨fun i => ⟨(f i).val - 1, by have := hmid i; omega⟩,
      fun i j hij => by have := hmono hij; have := hmid i; have := hmid j; change _ - 1 < _ - 1; omega,
      fun i j hij => ?_⟩
    have hlt := hord i j hij
    have hget : ∀ a : Fin pat.length, w[f a] = u[(f a).val - 1]'(by have := hmid a; omega) + 1 := by
      intro a
      have ha := hmid a
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (f a).val ≠ 0)
      simp only [Fin.getElem_fin, hm, Nat.succ_sub_one, w]
      rw [List.getElem_append_left (by simp only [List.length_cons, shiftWord, List.length_map, hulen]; omega)]
      simp only [Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map]
    rw [hget i, hget j] at hlt
    simp only [Fin.getElem_fin]
    omega
  · intro hocc
    rw [occurs_iff_strictMono hpat] at hocc ⊢
    rcases hocc with ⟨g, hmono, hord⟩
    refine ⟨fun i => ⟨(g i).val + 1, by have := (g i).isLt; omega⟩,
      fun i j hij => by have := hmono hij; change (g i).val + 1 < (g j).val + 1; omega,
      fun i j hij => ?_⟩
    have hlt := hord i j hij
    have hget : ∀ a : Fin pat.length, w[(g a).val + 1]'(by have := (g a).isLt; omega) = u[g a] + 1 := by
      intro a
      have ha := (g a).isLt
      simp only [w]
      rw [List.getElem_append_left (by simp only [List.length_cons, shiftWord, List.length_map, hulen]; omega)]
      simp only [List.getElem_cons_succ, shiftWord, List.getElem_map, Fin.getElem_fin]
    simp only [Fin.getElem_fin]
    rw [hget i, hget j]
    omega

lemma occurs_wrap_drop_right {k : ℕ} {τ : List ℕ}
    (hτ : τ.Perm (List.range' 1 k)) (hk : 2 ≤ k)
    (hfirst : τ[0]'(by have := hτ.length_eq; simp at this; omega) < k)
    (σ : List MBlock) :
    occurs (shiftWord 1 τ ++ [1]) (bWord (MBlock.wrap σ)) ↔ occurs τ (lWord σ) := by
  have hτlen : τ.length = k := by have := hτ.length_eq; simpa using this
  have hpat : (shiftWord 1 τ ++ [1]).Perm (List.range' 1 (k + 1)) := by
    have hsh : (shiftWord 1 τ).Perm (List.range' 2 k) := by simpa using shiftWord_perm 1 k hτ
    have h1 : (shiftWord 1 τ ++ [1]).Perm (1 :: shiftWord 1 τ) := List.perm_append_singleton 1 _
    exact h1.trans (List.Perm.cons 1 hsh)
  have hplen : (shiftWord 1 τ ++ [1]).length = k + 1 := by simp [shiftWord, hτlen]
  set u := lWord σ
  set w := ((lsize σ + 2) :: shiftWord 1 u) ++ [1]
  have hulen : u.length = lsize σ := lWord_length σ
  have hwlen : w.length = lsize σ + 2 := by simp [w, shiftWord, hulen]
  have hbp : w.Perm (List.range' 1 (lsize σ + 2)) := by
    have h := bWord_perm (MBlock.wrap σ); rw [bWord, bsize] at h; exact h
  rw [bWord]
  change occurs (shiftWord 1 τ ++ [1]) w ↔ occurs τ u
  constructor
  · intro hocc
    rw [occurs_iff_strictMono hpat] at hocc
    rcases hocc with ⟨f, hmono, hord⟩
    have hf0 : 0 < (f ⟨0, by omega⟩).val := by
      by_contra h0
      have h0eq : (f ⟨0, by omega⟩).val = 0 := by omega
      have hmem_k : k ∈ τ := hτ.symm.subset (List.mem_range'.mpr ⟨k - 1, by omega, by omega⟩)
      rcases List.mem_iff_getElem.mp hmem_k with ⟨j, hj, hvalj⟩
      have hlt := hord ⟨0, by omega⟩ ⟨j, by omega⟩ (by
        simp only [Fin.getElem_fin]
        rw [List.getElem_append_left (by simp [shiftWord, hτlen]; omega),
            List.getElem_append_left (by simp [shiftWord, hτlen]; omega)]
        simp only [shiftWord, List.getElem_map, hvalj]; omega)
      have hv0 : w[f ⟨0, by omega⟩] = lsize σ + 2 := by simp only [Fin.getElem_fin, h0eq]; rfl
      have hvj : w[f ⟨j, by omega⟩] ≤ lsize σ + 2 := (perm_mem_bounds hbp _ (List.getElem_mem _)).2
      omega
    -- All indices f(0)..f(k-1) are strictly < f(k) ≤ lsize σ + 1, so in 1..lsize σ!
    have hmid : ∀ i : Fin τ.length, 1 ≤ (f ⟨i.val, by omega⟩).val ∧ (f ⟨i.val, by omega⟩).val ≤ lsize σ := by
      intro i
      have h1 := Fin.le_iff_val_le_val.mp (hmono.monotone
        (show (⟨0, by omega⟩ : Fin (shiftWord 1 τ ++ [1]).length) ≤ ⟨i.val, by omega⟩ by exact Nat.zero_le _))
      have h2 : (f ⟨i.val, by omega⟩).val < (f ⟨k, by omega⟩).val :=
        hmono (show (⟨i.val, by omega⟩ : Fin (shiftWord 1 τ ++ [1]).length) < ⟨k, by omega⟩ by
          change i.val < k; omega)
      have h3 := (f ⟨k, by omega⟩).isLt
      omega
    rw [occurs_iff_strictMono hτ]
    refine ⟨fun i => ⟨(f ⟨i.val, by omega⟩).val - 1, by have := hmid i; omega⟩,
      fun i j hij => by
        have hlt := hmono (show (⟨i.val, by omega⟩ : Fin (shiftWord 1 τ ++ [1]).length) < ⟨j.val, by omega⟩ by exact hij)
        have := hmid i; have := hmid j; change _ - 1 < _ - 1; omega,
      fun i j hij => ?_⟩
    have hlt := hord ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by
      simp only [Fin.getElem_fin] at hij ⊢
      rw [List.getElem_append_left (by simp [shiftWord, hτlen]; omega),
          List.getElem_append_left (by simp [shiftWord, hτlen]; omega)]
      simp only [shiftWord, List.getElem_map]; omega)
    have hget : ∀ a : Fin τ.length, w[f ⟨a.val, by omega⟩] = u[(f ⟨a.val, by omega⟩).val - 1]'(by have := hmid a; omega) + 1 := by
      intro a
      have ha := hmid a
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (f ⟨a.val, by omega⟩).val ≠ 0)
      simp only [Fin.getElem_fin, hm, Nat.succ_sub_one, w]
      rw [List.getElem_append_left (by simp only [List.length_cons, shiftWord, List.length_map, hulen]; omega)]
      simp only [Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map]
    rw [hget i, hget j] at hlt
    simp only [Fin.getElem_fin]
    omega
  · intro hocc
    rw [occurs_iff_strictMono hτ] at hocc
    rw [occurs_iff_strictMono hpat]
    rcases hocc with ⟨g, hmono, hord⟩
    refine ⟨fun i => if hi : i.val < k then ⟨(g ⟨i.val, by omega⟩).val + 1, by have := (g ⟨i.val, by omega⟩).isLt; omega⟩
      else ⟨lsize σ + 1, by omega⟩, ?_, ?_⟩
    · intro i j hij
      have hij' : i.val < j.val := Fin.lt_def.mp hij
      by_cases hi : i.val < k
      · by_cases hj : j.val < k
        · simp only [hi, hj, ↓reduceDIte]
          have := hmono (show (⟨i.val, by omega⟩ : Fin τ.length) < ⟨j.val, by omega⟩ by exact hij')
          change _ + 1 < _ + 1; omega
        · simp only [hi, hj, ↓reduceDIte]
          have := (g ⟨i.val, by omega⟩).isLt; change _ + 1 < lsize σ + 1; omega
      · exfalso; have := j.isLt; omega
    · intro i j hij
      have hget : ∀ a : Fin (shiftWord 1 τ ++ [1]).length, (ha : a.val < k) →
          w[(g ⟨a.val, by omega⟩).val + 1]'(by have := (g ⟨a.val, by omega⟩).isLt; omega) = u[g ⟨a.val, by omega⟩] + 1 := by
        intro a ha
        have hlt := (g ⟨a.val, by omega⟩).isLt
        simp only [w]
        rw [List.getElem_append_left (by simp only [List.length_cons, shiftWord, List.length_map, hulen]; omega)]
        simp only [List.getElem_cons_succ, shiftWord, List.getElem_map, Fin.getElem_fin]
      have hlast_w : w[lsize σ + 1]'(by omega) = 1 := by
        simp only [w]
        rw [List.getElem_append_right (by simp only [List.length_cons, shiftWord, List.length_map, hulen]; exact Nat.le_refl _)]
        simp [shiftWord, hulen]
      by_cases hi : i.val < k
      · by_cases hj : j.val < k
        · simp only [hi, hj, ↓reduceDIte, Fin.getElem_fin]
          rw [hget i hi, hget j hj]
          have hij_τ : τ[(⟨i.val, by omega⟩ : Fin τ.length)] < τ[(⟨j.val, by omega⟩ : Fin τ.length)] := by
            simp only [Fin.getElem_fin] at hij ⊢
            rw [List.getElem_append_left (by simp [shiftWord, hτlen]; omega),
                List.getElem_append_left (by simp [shiftWord, hτlen]; omega)] at hij
            simp only [shiftWord, List.getElem_map] at hij; omega
          have h := hord ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij_τ
          omega
        · exfalso
          have hj_eq : j.val = k := by have := j.isLt; omega
          have hvj : (shiftWord 1 τ ++ [1])[j] = 1 := by
            simp only [Fin.getElem_fin, hj_eq]
            rw [List.getElem_append_right (by simp [shiftWord, hτlen])]
            simp [shiftWord, hτlen]
          have hvi : 1 ≤ (shiftWord 1 τ ++ [1])[i] := (perm_mem_bounds hpat _ (List.getElem_mem i.isLt)).1
          omega
      · by_cases hj : j.val < k
        · simp only [hi, hj, ↓reduceDIte, Fin.getElem_fin]
          rw [hlast_w, hget j hj]
          have := (perm_mem_bounds (lWord_perm σ) u[g ⟨j.val, by omega⟩] (List.getElem_mem _)).1
          omega
        · exfalso; have := i.isLt; have := j.isLt; have : i = j := Fin.ext (by omega); subst this; omega

lemma occurs_wrap_drop_left {k : ℕ} {τ : List ℕ}
    (hτ : τ.Perm (List.range' 1 k)) (hk : 2 ≤ k)
    (hlast : 1 < τ[k - 1]'(by have := hτ.length_eq; simp at this; omega))
    (σ : List MBlock) :
    occurs ((k + 1) :: τ) (bWord (MBlock.wrap σ)) ↔ occurs τ (lWord σ) := by
  have hτlen : τ.length = k := by have := hτ.length_eq; simpa using this
  have hpat : ((k + 1) :: τ).Perm (List.range' 1 (k + 1)) := by
    have h1 : ((k + 1) :: τ).Perm (τ ++ [k + 1]) := (List.perm_append_singleton (k + 1) τ).symm
    have h2 : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
      simpa [Nat.add_comm] using (range'_append 1 k 1).symm
    rw [h2]; exact h1.trans (hτ.append_right [k + 1])
  have hplen : ((k + 1) :: τ).length = k + 1 := by simp [hτlen]
  set u := lWord σ
  set w := ((lsize σ + 2) :: shiftWord 1 u) ++ [1]
  have hulen : u.length = lsize σ := lWord_length σ
  have hwlen : w.length = lsize σ + 2 := by simp [w, shiftWord, hulen]
  have hbp : w.Perm (List.range' 1 (lsize σ + 2)) := by
    have h := bWord_perm (MBlock.wrap σ); rw [bWord, bsize] at h; exact h
  rw [bWord]
  change occurs ((k + 1) :: τ) w ↔ occurs τ u
  constructor
  · intro hocc
    rw [occurs_iff_strictMono hpat] at hocc
    rcases hocc with ⟨f, hmono, hord⟩
    have hflast : (f ⟨k, by omega⟩).val < lsize σ + 1 := by
      by_contra hge
      have hlast_eq : (f ⟨k, by omega⟩).val = lsize σ + 1 := by have := (f ⟨k, by omega⟩).isLt; omega
      have hmem_1 : 1 ∈ τ := hτ.symm.subset (List.mem_range'.mpr ⟨0, by omega, by omega⟩)
      rcases List.mem_iff_getElem.mp hmem_1 with ⟨j, hj, hvalj⟩
      have hlt := hord ⟨j + 1, by omega⟩ ⟨k, by omega⟩ (by
        simp only [Fin.getElem_fin, List.getElem_cons_succ, hvalj]
        have hlast_eq' : ((k + 1) :: τ)[k]'(by omega) = τ[k - 1]'(by omega) := by
          obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          simp only [hk', Nat.succ_eq_add_one, List.getElem_cons_succ, Nat.add_sub_cancel]
        rw [hlast_eq']; exact hlast)
      have hvl : w[f ⟨k, by omega⟩] = 1 := by
        simp only [Fin.getElem_fin, hlast_eq, w]
        rw [List.getElem_append_right (by simp only [List.length_cons, shiftWord, List.length_map, hulen]; exact Nat.le_refl _)]
        simp [shiftWord, hulen]
      have hvj : 1 ≤ w[f ⟨j + 1, by omega⟩] := (perm_mem_bounds hbp _ (List.getElem_mem _)).1
      omega
    have hmid : ∀ i : Fin τ.length, 1 ≤ (f ⟨i.val + 1, by omega⟩).val ∧ (f ⟨i.val + 1, by omega⟩).val ≤ lsize σ := by
      intro i
      have h1 : (f ⟨0, by omega⟩).val < (f ⟨i.val + 1, by omega⟩).val :=
        hmono (show (⟨0, by omega⟩ : Fin ((k + 1) :: τ).length) < ⟨i.val + 1, by omega⟩ by change 0 < i.val + 1; omega)
      have h2 := Fin.le_iff_val_le_val.mp (hmono.monotone
        (show (⟨i.val + 1, by omega⟩ : Fin ((k + 1) :: τ).length) ≤ ⟨k, by omega⟩ by change i.val + 1 ≤ k; omega))
      omega
    rw [occurs_iff_strictMono hτ]
    refine ⟨fun i => ⟨(f ⟨i.val + 1, by omega⟩).val - 1, by have := hmid i; omega⟩,
      fun i j hij => by
        have hlt := hmono (show (⟨i.val + 1, by omega⟩ : Fin ((k + 1) :: τ).length) < ⟨j.val + 1, by omega⟩ by
          change i.val + 1 < j.val + 1; exact Nat.add_lt_add_right hij 1)
        have := hmid i; have := hmid j; change _ - 1 < _ - 1; omega,
      fun i j hij => ?_⟩
    have hlt := hord ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by
      simp only [Fin.getElem_fin, List.getElem_cons_succ] at hij ⊢; exact hij)
    have hget : ∀ a : Fin τ.length, w[f ⟨a.val + 1, by omega⟩] = u[(f ⟨a.val + 1, by omega⟩).val - 1]'(by have := hmid a; omega) + 1 := by
      intro a
      have ha := hmid a
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (f ⟨a.val + 1, by omega⟩).val ≠ 0)
      simp only [Fin.getElem_fin, hm, Nat.succ_sub_one, w]
      rw [List.getElem_append_left (by simp only [List.length_cons, shiftWord, List.length_map, hulen]; omega)]
      simp only [Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map]
    rw [hget i, hget j] at hlt
    simp only [Fin.getElem_fin]
    omega
  · intro hocc
    rw [occurs_iff_strictMono hτ] at hocc
    rw [occurs_iff_strictMono hpat]
    rcases hocc with ⟨g, hmono, hord⟩
    refine ⟨fun i => if hi : i.val = 0 then ⟨0, by omega⟩
      else ⟨(g ⟨i.val - 1, by have := i.isLt; omega⟩).val + 1, by have := (g ⟨i.val - 1, by have := i.isLt; omega⟩).isLt; omega⟩, ?_, ?_⟩
    · intro i j hij
      have hij' : i.val < j.val := Fin.lt_def.mp hij
      by_cases hi : i.val = 0
      · have hj : j.val ≠ 0 := by omega
        simp only [hi, hj, ↓reduceDIte]; change 0 < _ + 1; omega
      · have hj : j.val ≠ 0 := by omega
        simp only [hi, hj, ↓reduceDIte]
        have := hmono (show (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin τ.length) < ⟨j.val - 1, by have := j.isLt; omega⟩ by
          change i.val - 1 < j.val - 1; omega)
        change _ + 1 < _ + 1; omega
    · intro i j hij
      have hget : ∀ a : Fin ((k + 1) :: τ).length, (ha : a.val ≠ 0) →
          w[(g ⟨a.val - 1, by have := a.isLt; omega⟩).val + 1]'(by have := (g ⟨a.val - 1, by have := a.isLt; omega⟩).isLt; omega) =
          u[g ⟨a.val - 1, by have := a.isLt; omega⟩] + 1 := by
        intro a ha
        have hlt := (g ⟨a.val - 1, by have := a.isLt; omega⟩).isLt
        simp only [w]
        rw [List.getElem_append_left (by simp only [List.length_cons, shiftWord, List.length_map, hulen]; omega)]
        simp only [List.getElem_cons_succ, shiftWord, List.getElem_map, Fin.getElem_fin]
      by_cases hi : i.val = 0
      · exfalso
        have hvi : ((k + 1) :: τ)[i] = k + 1 := by simp [Fin.getElem_fin, hi]
        have hvj : ((k + 1) :: τ)[j] ≤ k + 1 := (perm_mem_bounds hpat _ (List.getElem_mem j.isLt)).2
        omega
      · by_cases hj : j.val = 0
        · simp only [hi, hj, ↓reduceDIte, Fin.getElem_fin]
          rw [hget i hi]
          have hv0 : w[0]'(by omega) = lsize σ + 2 := rfl
          rw [hv0]
          have := (perm_mem_bounds (lWord_perm σ) u[g ⟨i.val - 1, by have := i.isLt; omega⟩] (List.getElem_mem _)).2
          omega
        · simp only [hi, hj, ↓reduceDIte, Fin.getElem_fin]
          rw [hget i hi, hget j hj]
          have hij_τ : τ[(⟨i.val - 1, by have := i.isLt; omega⟩ : Fin τ.length)] < τ[(⟨j.val - 1, by have := j.isLt; omega⟩ : Fin τ.length)] := by
            have h1 : ((k + 1) :: τ)[i.val] = τ[i.val - 1]'(by have := i.isLt; omega) := by
              obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi
              simp only [hi', Nat.succ_eq_add_one, List.getElem_cons_succ, Nat.add_sub_cancel]
            have h2 : ((k + 1) :: τ)[j.val] = τ[j.val - 1]'(by have := j.isLt; omega) := by
              obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj
              simp only [hj', Nat.succ_eq_add_one, List.getElem_cons_succ, Nat.add_sub_cancel]
            simp only [Fin.getElem_fin] at hij ⊢; rw [h1, h2] at hij; exact hij
          have h := hord ⟨i.val - 1, by have := i.isLt; omega⟩ ⟨j.val - 1, by have := j.isLt; omega⟩ hij_τ
          omega

lemma occurs_wrap_drop_both {k : ℕ} {τ : List ℕ}
    (hτ : τ.Perm (List.range' 1 k)) (hk : 1 ≤ k) (σ : List MBlock) :
    occurs (((k + 2) :: shiftWord 1 τ) ++ [1]) (bWord (MBlock.wrap σ)) ↔ occurs τ (lWord σ) := by
  have hτlen : τ.length = k := by have := hτ.length_eq; simpa using this
  have hpat : (((k + 2) :: shiftWord 1 τ) ++ [1]).Perm (List.range' 1 (k + 2)) := by
    have hsh : (shiftWord 1 τ).Perm (List.range' 2 k) := by simpa using shiftWord_perm 1 k hτ
    have h1 : (((k + 2) :: shiftWord 1 τ) ++ [1]).Perm (1 :: (k + 2) :: shiftWord 1 τ) :=
      List.perm_append_singleton 1 _
    have h2 : ((k + 2) :: shiftWord 1 τ).Perm (List.range' 2 k ++ [k + 2]) :=
      ((List.perm_append_singleton (k + 2) _).symm).trans (hsh.append_right [k + 2])
    have hr : List.range' 1 (k + 2) = 1 :: (List.range' 2 k ++ [k + 2]) := by
      have h3 : List.range' 2 (k + 1) = List.range' 2 k ++ [k + 2] := by simpa [Nat.add_comm] using (range'_append 2 k 1).symm
      rw [← h3]; rfl
    rw [hr]; exact h1.trans (List.Perm.cons 1 h2)
  have hplen : (((k + 2) :: shiftWord 1 τ) ++ [1]).length = k + 2 := by simp [shiftWord, hτlen]
  set u := lWord σ
  set w := ((lsize σ + 2) :: shiftWord 1 u) ++ [1]
  have hulen : u.length = lsize σ := lWord_length σ
  have hwlen : w.length = lsize σ + 2 := by simp [w, shiftWord, hulen]
  rw [bWord]
  change occurs (((k + 2) :: shiftWord 1 τ) ++ [1]) w ↔ occurs τ u
  constructor
  · intro hocc
    rw [occurs_iff_strictMono hpat] at hocc
    rcases hocc with ⟨f, hmono, hord⟩
    have hmid : ∀ i : Fin τ.length, 1 ≤ (f ⟨i.val + 1, by omega⟩).val ∧ (f ⟨i.val + 1, by omega⟩).val ≤ lsize σ := by
      intro i
      have h1 : (f ⟨0, by omega⟩).val < (f ⟨i.val + 1, by omega⟩).val :=
        hmono (show (⟨0, by omega⟩ : Fin (((k + 2) :: shiftWord 1 τ) ++ [1]).length) < ⟨i.val + 1, by omega⟩ by change 0 < i.val + 1; omega)
      have h2 : (f ⟨i.val + 1, by omega⟩).val < (f ⟨k + 1, by omega⟩).val :=
        hmono (show (⟨i.val + 1, by omega⟩ : Fin (((k + 2) :: shiftWord 1 τ) ++ [1]).length) < ⟨k + 1, by omega⟩ by change i.val + 1 < k + 1; omega)
      have h3 := (f ⟨k + 1, by omega⟩).isLt
      omega
    rw [occurs_iff_strictMono hτ]
    refine ⟨fun i => ⟨(f ⟨i.val + 1, by omega⟩).val - 1, by have := hmid i; omega⟩,
      fun i j hij => by
        have hlt := hmono (show (⟨i.val + 1, by omega⟩ : Fin (((k + 2) :: shiftWord 1 τ) ++ [1]).length) < ⟨j.val + 1, by omega⟩ by
          change i.val + 1 < j.val + 1; exact Nat.add_lt_add_right hij 1)
        have := hmid i; have := hmid j; change _ - 1 < _ - 1; omega,
      fun i j hij => ?_⟩
    have hlt := hord ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by
      simp only [Fin.getElem_fin] at hij ⊢
      rw [List.getElem_append_left (by simp [shiftWord, hτlen]; omega),
          List.getElem_append_left (by simp [shiftWord, hτlen]; omega)]
      simp only [List.getElem_cons_succ, shiftWord, List.getElem_map]; omega)
    have hget : ∀ a : Fin τ.length, w[f ⟨a.val + 1, by omega⟩] = u[(f ⟨a.val + 1, by omega⟩).val - 1]'(by have := hmid a; omega) + 1 := by
      intro a
      have ha := hmid a
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (f ⟨a.val + 1, by omega⟩).val ≠ 0)
      simp only [Fin.getElem_fin, hm, Nat.succ_sub_one, w]
      rw [List.getElem_append_left (by simp only [List.length_cons, shiftWord, List.length_map, hulen]; omega)]
      simp only [Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map]
    rw [hget i, hget j] at hlt
    simp only [Fin.getElem_fin]
    omega
  · intro hocc
    rw [occurs_iff_strictMono hτ] at hocc
    rw [occurs_iff_strictMono hpat]
    rcases hocc with ⟨g, hmono, hord⟩
    refine ⟨fun i =>
      if hi0 : i.val = 0 then ⟨0, by omega⟩
      else if hik : i.val ≤ k then ⟨(g ⟨i.val - 1, by omega⟩).val + 1, by have := (g ⟨i.val - 1, by omega⟩).isLt; omega⟩
      else ⟨lsize σ + 1, by omega⟩, ?_, ?_⟩
    · intro i j hij
      have hij' : i.val < j.val := Fin.lt_def.mp hij
      by_cases hi0 : i.val = 0
      · have hj0 : j.val ≠ 0 := by omega
        by_cases hjk : j.val ≤ k
        · simp only [hi0, hj0, hjk, ↓reduceDIte]; change 0 < _ + 1; omega
        · simp only [hi0, hj0, hjk, ↓reduceDIte]; change 0 < lsize σ + 1; omega
      · by_cases hik : i.val ≤ k
        · have hj0 : j.val ≠ 0 := by omega
          by_cases hjk : j.val ≤ k
          · simp only [hi0, hik, hj0, hjk, ↓reduceDIte]
            have := hmono (show (⟨i.val - 1, by omega⟩ : Fin τ.length) < ⟨j.val - 1, by omega⟩ by change i.val - 1 < j.val - 1; omega)
            change _ + 1 < _ + 1; omega
          · simp only [hi0, hik, hj0, hjk, ↓reduceDIte]
            have := (g ⟨i.val - 1, by omega⟩).isLt; change _ + 1 < lsize σ + 1; omega
        · exfalso; have := j.isLt; omega
    · intro i j hij
      have hget : ∀ a : Fin (((k + 2) :: shiftWord 1 τ) ++ [1]).length, (ha0 : a.val ≠ 0) → (hak : a.val ≤ k) →
          w[(g ⟨a.val - 1, by omega⟩).val + 1]'(by have := (g ⟨a.val - 1, by omega⟩).isLt; omega) =
          u[g ⟨a.val - 1, by omega⟩] + 1 := by
        intro a ha0 hak
        have hlt := (g ⟨a.val - 1, by omega⟩).isLt
        simp only [w]
        rw [List.getElem_append_left (by simp only [List.length_cons, shiftWord, List.length_map, hulen]; omega)]
        simp only [List.getElem_cons_succ, shiftWord, List.getElem_map, Fin.getElem_fin]
      have hw0 : w[0]'(by omega) = lsize σ + 2 := rfl
      have hwlast : w[lsize σ + 1]'(by omega) = 1 := by
        simp only [w]
        rw [List.getElem_append_right (by simp only [List.length_cons, shiftWord, List.length_map, hulen]; exact Nat.le_refl _)]
        simp [shiftWord, hulen]
      by_cases hi0 : i.val = 0
      · exfalso
        have hvi : (((k + 2) :: shiftWord 1 τ) ++ [1])[i] = k + 2 := by simp [Fin.getElem_fin, hi0]
        have hvj : (((k + 2) :: shiftWord 1 τ) ++ [1])[j] ≤ k + 2 := (perm_mem_bounds hpat _ (List.getElem_mem j.isLt)).2
        omega
      · by_cases hik : i.val ≤ k
        · by_cases hj0 : j.val = 0
          · simp only [hi0, hik, hj0, ↓reduceDIte, Fin.getElem_fin]
            rw [hget i hi0 hik, hw0]
            have := (perm_mem_bounds (lWord_perm σ) u[g ⟨i.val - 1, by omega⟩] (List.getElem_mem _)).2
            omega
          · by_cases hjk : j.val ≤ k
            · simp only [hi0, hik, hj0, hjk, ↓reduceDIte, Fin.getElem_fin]
              rw [hget i hi0 hik, hget j hj0 hjk]
              have hij_τ : τ[(⟨i.val - 1, by omega⟩ : Fin τ.length)] < τ[(⟨j.val - 1, by omega⟩ : Fin τ.length)] := by
                have h1 : (((k + 2) :: shiftWord 1 τ) ++ [1])[i.val] = τ[i.val - 1]'(by omega) + 1 := by
                  rw [List.getElem_append_left (by simp [shiftWord, hτlen]; omega)]
                  obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
                  simp only [hi', Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map, Nat.add_sub_cancel]
                have h2 : (((k + 2) :: shiftWord 1 τ) ++ [1])[j.val] = τ[j.val - 1]'(by omega) + 1 := by
                  rw [List.getElem_append_left (by simp [shiftWord, hτlen]; omega)]
                  obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
                  simp only [hj', Nat.succ_eq_add_one, List.getElem_cons_succ, shiftWord, List.getElem_map, Nat.add_sub_cancel]
                simp only [Fin.getElem_fin] at hij ⊢; rw [h1, h2] at hij; omega
              have h := hord ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hij_τ
              omega
            · exfalso
              have hj_eq : j.val = k + 1 := by have := j.isLt; omega
              have hvj : (((k + 2) :: shiftWord 1 τ) ++ [1])[j] = 1 := by
                simp only [Fin.getElem_fin, hj_eq]
                rw [List.getElem_append_right (by simp [shiftWord, hτlen])]
                simp [shiftWord, hτlen]
              have hvi : 1 ≤ (((k + 2) :: shiftWord 1 τ) ++ [1])[i] := (perm_mem_bounds hpat _ (List.getElem_mem i.isLt)).1
              omega
        · by_cases hj0 : j.val = 0
          · simp only [hi0, hik, hj0, ↓reduceDIte, Fin.getElem_fin]
            rw [hwlast, hw0]; omega
          · by_cases hjk : j.val ≤ k
            · simp only [hi0, hik, hj0, hjk, ↓reduceDIte, Fin.getElem_fin]
              rw [hwlast, hget j hj0 hjk]
              have := (perm_mem_bounds (lWord_perm σ) u[g ⟨j.val - 1, by omega⟩] (List.getElem_mem _)).1
              omega
            · exfalso; have := i.isLt; have := j.isLt; have : i = j := Fin.ext (by omega); subst this; omega


/-! numnumnum Arithmetic recurrences for fibSeq, bCount, tSeq, pellSeq -/

def fibSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => fibSeq (n + 1) + fibSeq n

lemma fibSeq_sum_rec (n : ℕ) :
    fibSeq (n + 1) = 1 + ∑ k ∈ Finset.range n, fibSeq k := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    cases m with
    | zero => decide
    | succ r => rfl

lemma bCount_sum_rec (n : ℕ) :
    bCount (n + 1) = bCount n + ∑ k ∈ Finset.range n, bCount k := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h2 : bCount (m + 2) = 2 * bCount (m + 1) := by
      cases m with
      | zero => decide
      | succ r => change 2 ^ (r + 2) = 2 * 2 ^ (r + 1); ring
    change bCount (m + 2) = bCount (m + 1) + (∑ k ∈ Finset.range m, bCount k + bCount m)
    omega

lemma bCount_fib_rec (n : ℕ) :
    bCount (n + 1) = fibSeq n + ∑ k ∈ Finset.range n, bCount k * fibSeq (n - 1 - k) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hsplit :
          ∑ k ∈ Finset.range (m + 2), bCount k * fibSeq (m + 1 - k) =
          bCount (m + 1) * 1 + bCount m * 1 +
          ∑ k ∈ Finset.range m, bCount k * (fibSeq (m - k) + fibSeq (m - 1 - k)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hsub1 : m + 1 - (m + 1) = 0 := by omega
        have hsub2 : m + 1 - m = 1 := by omega
        rw [hsub1, hsub2]
        have hf0 : fibSeq 0 = 1 := rfl
        have hf1 : fibSeq 1 = 1 := rfl
        rw [hf0, hf1]
        have hcongr : ∑ k ∈ Finset.range m, bCount k * fibSeq (m + 1 - k) =
            ∑ k ∈ Finset.range m, bCount k * (fibSeq (m - k) + fibSeq (m - 1 - k)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          have heq : m + 1 - k = (m - 1 - k) + 2 := by omega
          have heq2 : m - k = (m - 1 - k) + 1 := by omega
          rw [heq, heq2]; rfl
        rw [hcongr]; ring
      have hsum_add :
          ∑ k ∈ Finset.range m, bCount k * (fibSeq (m - k) + fibSeq (m - 1 - k)) =
          (∑ k ∈ Finset.range m, bCount k * fibSeq (m - k)) +
          (∑ k ∈ Finset.range m, bCount k * fibSeq (m - 1 - k)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun k _ => mul_add _ _ _)
      have hprev1 :
          ∑ k ∈ Finset.range (m + 1), bCount k * fibSeq (m - k) =
          bCount m * 1 + ∑ k ∈ Finset.range m, bCount k * fibSeq (m - k) := by
        rw [Finset.sum_range_succ]
        have : m - m = 0 := by omega
        rw [this]; change _ = bCount m * 1 + _; rw [show fibSeq 0 = 1 from rfl]; ring
      have hfib_rec : fibSeq (m + 2) = fibSeq (m + 1) + fibSeq m := rfl
      have hb_rec : bCount (m + 3) = bCount (m + 2) + 2 * bCount (m + 1) := by
        change 2 ^ (m + 2) = 2 ^ (m + 1) + 2 * 2 ^ m; ring
      change bCount (m + 3) = fibSeq (m + 2) + ∑ k ∈ Finset.range (m + 2), bCount k * fibSeq (m + 1 - k)
      change bCount (m + 2) = fibSeq (m + 1) + ∑ k ∈ Finset.range (m + 1), bCount k * fibSeq (m - k) at h1
      change bCount (m + 1) = fibSeq m + ∑ k ∈ Finset.range m, bCount k * fibSeq (m - 1 - k) at h0
      rw [hsplit, hsum_add, hfib_rec]
      rw [hprev1] at h1
      omega

def tSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | n + 3 => 2 * tSeq (n + 2) + tSeq (n + 1) - tSeq n

lemma tSeq_mono (n : ℕ) : tSeq n ≤ tSeq (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      change tSeq (m + 3) ≤ tSeq (m + 4)
      change tSeq (m + 2) ≤ tSeq (m + 3) at h1
      change tSeq (m + 1) ≤ tSeq (m + 2) at h2
      have hr : tSeq (m + 4) = 2 * tSeq (m + 3) + tSeq (m + 2) - tSeq (m + 1) := rfl
      omega

lemma tSeq_fib_rec (n : ℕ) :
    tSeq (n + 1) = tSeq n + ∑ k ∈ Finset.range n, fibSeq k * tSeq (n - 1 - k) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h0 := ih (m + 1) (by omega)
      have hsplit :
          ∑ k ∈ Finset.range (m + 3), fibSeq k * tSeq (m + 2 - k) =
          tSeq (m + 2) + tSeq (m + 1) +
          ∑ k ∈ Finset.range (m + 1), (fibSeq (k + 1) + fibSeq k) * tSeq (m - k) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hf0 : fibSeq 0 = 1 := rfl
        have hf1 : fibSeq 1 = 1 := rfl
        have hsub0 : m + 2 - 0 = m + 2 := rfl
        have hsub1 : m + 2 - 1 = m + 1 := rfl
        have hsub2 : ∀ k, m + 2 - (k + 1 + 1) = m - k := fun k => by omega
        have hf2 : ∀ k, fibSeq (k + 1 + 1) = fibSeq (k + 1) + fibSeq k := fun _ => rfl
        simp only [hf0, hf1, one_mul, hsub0, hsub1, hsub2, hf2]
        ring
      have hsum_add :
          ∑ k ∈ Finset.range (m + 1), (fibSeq (k + 1) + fibSeq k) * tSeq (m - k) =
          (∑ k ∈ Finset.range (m + 1), fibSeq (k + 1) * tSeq (m - k)) +
          (∑ k ∈ Finset.range (m + 1), fibSeq k * tSeq (m - k)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun k _ => add_mul _ _ _)
      have hprev1 :
          ∑ k ∈ Finset.range (m + 2), fibSeq k * tSeq (m + 1 - k) =
          tSeq (m + 1) + ∑ k ∈ Finset.range (m + 1), fibSeq (k + 1) * tSeq (m - k) := by
        rw [Finset.sum_range_succ']
        have hf0 : fibSeq 0 = 1 := rfl
        have hsub0 : m + 1 - 0 = m + 1 := rfl
        have hsub1 : ∀ k, m + 1 - (k + 1) = m - k := fun k => by omega
        simp only [hf0, one_mul, hsub0, hsub1]; ring
      have ht_rec : tSeq (m + 4) = 2 * tSeq (m + 3) + tSeq (m + 2) - tSeq (m + 1) := rfl
      have hmono1 := tSeq_mono (m + 1)
      have hmono2 := tSeq_mono (m + 2)
      change tSeq (m + 4) = tSeq (m + 3) + ∑ k ∈ Finset.range (m + 3), fibSeq k * tSeq (m + 2 - k)
      change tSeq (m + 3) = tSeq (m + 2) + ∑ k ∈ Finset.range (m + 2), fibSeq k * tSeq (m + 1 - k) at h1
      change tSeq (m + 2) = tSeq (m + 1) + ∑ k ∈ Finset.range (m + 1), fibSeq k * tSeq (m - k) at h0
      rw [hsplit, hsum_add]
      rw [hprev1] at h1
      omega

lemma pellSeq_tSeq_rec (n : ℕ) :
    pellSeq (n + 1) = tSeq n + ∑ k ∈ Finset.range n, pellSeq k * tSeq (n - 1 - k) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | m + 4 =>
      have h3 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h1 := ih (m + 1) (by omega)
      -- Express ∑_{k < m+4} pellSeq k * tSeq (m+3 - k) using tSeq (r+3) = 2*tSeq (r+2) + tSeq (r+1) - tSeq r
      have hsplit :
          ∑ k ∈ Finset.range (m + 4), pellSeq k * tSeq (m + 3 - k) +
          ∑ k ∈ Finset.range (m + 1), pellSeq k * tSeq (m - k) =
          pellSeq (m + 3) * 1 + pellSeq (m + 2) * 1 + pellSeq (m + 1) * 2 +
          2 * ∑ k ∈ Finset.range (m + 1), pellSeq k * tSeq (m + 2 - k) +
          ∑ k ∈ Finset.range (m + 1), pellSeq k * tSeq (m + 1 - k) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have hs0 : m + 3 - (m + 3) = 0 := by omega
        have hs1 : m + 3 - (m + 2) = 1 := by omega
        have hs2 : m + 3 - (m + 1) = 2 := by omega
        rw [hs0, hs1, hs2]
        have ht0 : tSeq 0 = 1 := rfl
        have ht1 : tSeq 1 = 1 := rfl
        have ht2 : tSeq 2 = 2 := rfl
        rw [ht0, ht1, ht2]
        have hcomb :
            ∑ k ∈ Finset.range (m + 1), pellSeq k * tSeq (m + 3 - k) +
            ∑ k ∈ Finset.range (m + 1), pellSeq k * tSeq (m - k) =
            2 * ∑ k ∈ Finset.range (m + 1), pellSeq k * tSeq (m + 2 - k) +
            ∑ k ∈ Finset.range (m + 1), pellSeq k * tSeq (m + 1 - k) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          have heq3 : m + 3 - k = (m - k) + 3 := by omega
          have heq2 : m + 2 - k = (m - k) + 2 := by omega
          have heq1 : m + 1 - k = (m - k) + 1 := by omega
          have htr : tSeq ((m - k) + 3) = 2 * tSeq ((m - k) + 2) + tSeq ((m - k) + 1) - tSeq (m - k) := rfl
          have hle : tSeq (m - k) ≤ tSeq ((m - k) + 1) := tSeq_mono (m - k)
          have hadd : tSeq (m + 3 - k) + tSeq (m - k) = 2 * tSeq (m + 2 - k) + tSeq (m + 1 - k) := by
            rw [heq3, heq2, heq1, htr]; omega
          calc pellSeq k * tSeq (m + 3 - k) + pellSeq k * tSeq (m - k)
              = pellSeq k * (tSeq (m + 3 - k) + tSeq (m - k)) := by ring
            _ = pellSeq k * (2 * tSeq (m + 2 - k) + tSeq (m + 1 - k)) := by rw [hadd]
            _ = 2 * (pellSeq k * tSeq (m + 2 - k)) + pellSeq k * tSeq (m + 1 - k) := by ring
        omega
      have h3_split :
          ∑ k ∈ Finset.range (m + 3), pellSeq k * tSeq (m + 2 - k) =
          pellSeq (m + 2) * 1 + pellSeq (m + 1) * 1 +
          ∑ k ∈ Finset.range (m + 1), pellSeq k * tSeq (m + 2 - k) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hs0 : m + 2 - (m + 2) = 0 := by omega
        have hs1 : m + 2 - (m + 1) = 1 := by omega
        rw [hs0, hs1]; rw [show tSeq 0 = 1 from rfl, show tSeq 1 = 1 from rfl]; ring
      have h2_split :
          ∑ k ∈ Finset.range (m + 2), pellSeq k * tSeq (m + 1 - k) =
          pellSeq (m + 1) * 1 + ∑ k ∈ Finset.range (m + 1), pellSeq k * tSeq (m + 1 - k) := by
        rw [Finset.sum_range_succ]
        have hs0 : m + 1 - (m + 1) = 0 := by omega
        rw [hs0, show tSeq 0 = 1 from rfl]; ring
      have ht_rec : tSeq (m + 4) = 2 * tSeq (m + 3) + tSeq (m + 2) - tSeq (m + 1) := rfl
      have ht_le : tSeq (m + 1) ≤ tSeq (m + 2) := tSeq_mono (m + 1)
      have hp_rec3 := pellSeq_rec (m + 3)
      have hp_rec2 := pellSeq_rec (m + 2)
      have hp_rec1 := pellSeq_rec (m + 1)
      have hp_pos1 := pellSeq_pos (m + 1)
      have hp_pos2 := pellSeq_pos (m + 2)
      have hp_pos3 := pellSeq_pos (m + 3)
      have hp_pos4 := pellSeq_pos (m + 4)
      change pellSeq (m + 5) = tSeq (m + 4) + ∑ k ∈ Finset.range (m + 4), pellSeq k * tSeq (m + 3 - k)
      change pellSeq (m + 4) = tSeq (m + 3) + ∑ k ∈ Finset.range (m + 3), pellSeq k * tSeq (m + 2 - k) at h3
      change pellSeq (m + 3) = tSeq (m + 2) + ∑ k ∈ Finset.range (m + 2), pellSeq k * tSeq (m + 1 - k) at h2
      change pellSeq (m + 2) = tSeq (m + 1) + ∑ k ∈ Finset.range (m + 1), pellSeq k * tSeq (m - k) at h1
      change pellSeq (m + 5) = 2 * pellSeq (m + 4) + pellSeq (m + 3) - 1 at hp_rec3
      change pellSeq (m + 4) = 2 * pellSeq (m + 3) + pellSeq (m + 2) - 1 at hp_rec2
      change pellSeq (m + 3) = 2 * pellSeq (m + 2) + pellSeq (m + 1) - 1 at hp_rec1
      rw [h3_split] at h3
      rw [h2_split] at h2
      omega

lemma pellSeq_block_rec_rev (n : ℕ) :
    pellSeq (n + 1) = pellSeq n + ∑ k ∈ Finset.range n, pellSeq k * bCount (n - 1 - k) := by
  rw [pellSeq_block_rec n]
  congr 1
  refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
  · intro b hb; rw [Finset.mem_range] at hb; exact ⟨n - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk; rw [Finset.mem_range] at hk; rw [show n - 1 - (n - 1 - k) = k by omega, mul_comm]

/-! numnumnum Auxiliary pattern counts on avMList -/

lemma avMList_12 (n : ℕ) : (avMList [1, 2] n).ncard = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact avMList_zero [1, 2] (by decide)
    | 1 =>
      have heq : avMList [1, 2] 1 = {[MBlock.one]} := by
        ext bs
        constructor
        · rintro ⟨hsz, _⟩
          cases bs with
          | nil => simp [lsize] at hsz
          | cons b t =>
            cases b with
            | one =>
              cases t with
              | nil => rfl
              | cons b2 t2 => have := bsize_pos b2; simp [lsize, bsize] at hsz; omega
            | wrap σ => rw [lsize_cons, bsize] at hsz; omega
        · rintro rfl
          refine ⟨by rw [lsize_cons, bsize, lsize_nil], ?_⟩
          rw [occurs_iff_strictMono (by decide : ([1, 2] : List ℕ).Perm (List.range' 1 2))]
          rintro ⟨f, hmono, _⟩
          have h01 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val :=
            hmono (show (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩ by decide)
          have h1 : (f ⟨1, by decide⟩).val < (lWord [MBlock.one]).length := (f ⟨1, by decide⟩).isLt
          have hlen : (lWord [MBlock.one]).length = 1 := by rw [lWord_length, lsize_cons, bsize, lsize_nil]
          omega
      rw [heq, Set.ncard_singleton]
    | m + 2 =>
      have hperm12 : ([1, 2] : List ℕ).Perm (List.range' 1 2) := by decide
      have h12_cons : ∀ b rest, rest ≠ [] → occurs [1, 2] (lWord (b :: rest)) := by
        intro b rest hne
        rw [lWord_cons, occurs_iff_strictMono hperm12]
        have hblen : 0 < (bWord b).length := by rw [bWord_length]; exact bsize_pos b
        have hrlen : 0 < (lWord rest).length := by
          cases rest with
          | nil => exact absurd rfl hne
          | cons b2 t2 => rw [lWord_length, lsize_cons]; have := bsize_pos b2; omega
        refine ⟨fun i => if i.val = 0 then ⟨0, by simp; omega⟩ else ⟨(bWord b).length, by simp [shiftWord]; omega⟩,
          fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢; omega,
          fun i j hij => by
            fin_cases i <;> fin_cases j <;> simp at hij ⊢
            rw [List.getElem_append_left hblen]
            have h1 := (perm_mem_bounds (bWord_perm b) _ (List.getElem_mem hblen)).2
            have h2 : bsize b < (shiftWord (bsize b) (lWord rest))[0]'(by simp [shiftWord]; omega) := by
              simp only [shiftWord, List.getElem_map]
              have := (perm_mem_bounds (lWord_perm rest) _ (List.getElem_mem hrlen)).1; omega
            omega⟩
      have h12_wrap : ∀ σ, occurs [1, 2] (bWord (MBlock.wrap σ)) ↔ occurs [1, 2] (lWord σ) := by
        intro σ
        exact occurs_wrap_drop_ends hperm12 (by omega) (by simp) (by simp) σ
      have himg : avMList [1, 2] (m + 2) = (fun σ => [MBlock.wrap σ]) '' (avMList [1, 2] m) := by
        ext bs
        simp only [avMList, Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨hsz, hav⟩
          cases bs with
          | nil => simp [lsize] at hsz
          | cons b rest =>
            have hrest_nil : rest = [] := by
              by_contra hne; exact hav (h12_cons b rest hne)
            subst hrest_nil
            cases b with
            | one => simp [lsize, bsize] at hsz
            | wrap σ =>
              refine ⟨σ, ⟨?_, ?_⟩, rfl⟩
              · rw [lsize_cons, bsize, lsize_nil] at hsz; change lsize σ + 2 + 0 = m + 2 at hsz; omega
              · intro hocc; apply hav
                rw [lWord_cons]; exact occurs_sublist_of_shift hperm12 ((h12_wrap σ).mpr hocc)
        · rintro ⟨σ, ⟨hσsz, hσav⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [lsize_cons, bsize, lsize_nil]; change lsize σ + 2 + 0 = m + 2; omega
          · intro hocc; apply hσav
            rw [lWord_cons, lWord_nil, show shiftWord (bsize (MBlock.wrap σ)) [] = [] from rfl, List.append_nil] at hocc
            exact (h12_wrap σ).mp hocc
      rw [himg, Set.ncard_image_of_injective _ (fun a b h => by injection h with h1 _; injection h1), ih m (by omega)]

lemma avMList_21 (n : ℕ) : (avMList [2, 1] n).ncard = 1 := by
  have hperm21 : ([2, 1] : List ℕ).Perm (List.range' 1 2) := by decide
  have hind21 : isSumIndecomp [2, 1] := by
    intro r hr1 hr2; simp at hr2; interval_cases r
    exact ⟨⟨0, by decide⟩, by decide, by decide⟩
  have h21_one : ¬ occurs [2, 1] (bWord MBlock.one) := by
    rw [occurs_iff_strictMono hperm21]; rintro ⟨f, hmono, _⟩
    have h01 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val :=
      hmono (show (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩ by decide)
    have h1 : (f ⟨1, by decide⟩).val < (bWord MBlock.one).length := (f ⟨1, by decide⟩).isLt
    simp only [bWord, List.length_cons, List.length_nil] at h1; omega
  have h21_wrap : ∀ σ, occurs [2, 1] (bWord (MBlock.wrap σ)) := by
    intro σ
    rw [occurs_iff_strictMono hperm21]
    have hlen : (bWord (MBlock.wrap σ)).length = lsize σ + 2 := by rw [bWord_length, bsize]; rfl
    refine ⟨fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨lsize σ + 1, by omega⟩,
      fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
      fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        have h0 : (bWord (MBlock.wrap σ))[0]'(by omega) = lsize σ + 2 := by simp [bWord]
        have hl : (bWord (MBlock.wrap σ))[lsize σ + 1]'(by omega) = 1 := by
          simp only [bWord]
          rw [List.getElem_append_right (by change ((lsize σ + 2) :: shiftWord 1 (lWord σ)).length ≤ lsize σ + 1; simp [shiftWord, lWord_length])]
          simp [shiftWord, lWord_length]
        rw [h0, hl]; omega⟩
  induction n with
  | zero => exact avMList_zero [2, 1] (by decide)
  | succ m ih =>
    have himg : avMList [2, 1] (m + 1) = (fun rest => MBlock.one :: rest) '' (avMList [2, 1] m) := by
      ext bs
      simp only [avMList, Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨hsz, hav⟩
        cases bs with
        | nil => simp [lsize] at hsz
        | cons b rest =>
          rw [occurs_lWord_cons_of_indecomp hperm21 hind21] at hav
          cases b with
          | one =>
            refine ⟨rest, ⟨?_, fun h => hav (Or.inr h)⟩, rfl⟩
            rw [lsize_cons, bsize] at hsz; omega
          | wrap σ => exact absurd (Or.inl (h21_wrap σ)) hav
      · rintro ⟨rest, ⟨hsz, hav⟩, rfl⟩
        refine ⟨by rw [lsize_cons, bsize]; omega, ?_⟩
        rw [occurs_lWord_cons_of_indecomp hperm21 hind21]
        exact not_or.mpr ⟨h21_one, hav⟩
    rw [himg, Set.ncard_image_of_injective _ (fun a b h => by injection h), ih]

lemma avMList_321 (n : ℕ) : (avMList [3, 2, 1] n).ncard = fibSeq n := by
  have hperm321 : ([3, 2, 1] : List ℕ).Perm (List.range' 1 3) := by decide
  have hind321 : isSumIndecomp [3, 2, 1] := by
    intro r hr1 hr2; simp at hr2; interval_cases r
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
  have h321_one : ¬ occurs [3, 2, 1] (bWord MBlock.one) := by
    rw [occurs_iff_strictMono hperm321]; rintro ⟨f, hmono, _⟩
    have h01 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val :=
      hmono (show (⟨0, by decide⟩ : Fin 3) < ⟨1, by decide⟩ by decide)
    have h1 : (f ⟨1, by decide⟩).val < (bWord MBlock.one).length := (f ⟨1, by decide⟩).isLt
    simp only [bWord, List.length_cons, List.length_nil] at h1; omega
  have h321_wrap : ∀ σ, occurs [3, 2, 1] (bWord (MBlock.wrap σ)) ↔ lsize σ ≠ 0 := by
    intro σ
    have h1 : ([1] : List ℕ).Perm (List.range' 1 1) := by decide
    have h := occurs_wrap_drop_both h1 (by omega) σ
    change occurs [3, 2, 1] (bWord (MBlock.wrap σ)) ↔ occurs [1] (lWord σ) at h
    rw [h, occurs_iff_strictMono h1]
    constructor
    · rintro ⟨f, _, _⟩
      have hlt := (f ⟨0, by decide⟩).isLt; have hlw := lWord_length σ; omega
    · intro hne
      refine ⟨fun _ => ⟨0, by rw [lWord_length]; omega⟩,
        fun i j hij => by fin_cases i; fin_cases j; simp at hij,
        fun i j hij => by fin_cases i; fin_cases j; simp at hij⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact avMList_zero [3, 2, 1] (by decide)
    | m + 1 =>
      let P2 : ℕ → Set (List MBlock) := fun k => if k = 0 then {[]} else ∅
      have hstep := avMList_block_step (n := m) (S := avMList [3, 2, 1] (m + 1))
        (Q1 := avMList [3, 2, 1] m) (P2 := P2) (Q2 := avMList [3, 2, 1])
        (avMList_finite _ _)
        (fun k _ => by dsimp [P2]; split_ifs <;> simp)
        (fun k _ => avMList_finite _ _)
        (fun k _ σ hσ => by dsimp [P2] at hσ; split_ifs at hσ with hk <;> simp at hσ; subst hk; subst hσ; rfl)
        (by
          intro bs
          simp only [avMList, Set.mem_setOf_eq]
          constructor
          · rintro ⟨hsz, hav⟩
            cases bs with
            | nil => simp [lsize] at hsz
            | cons b rest =>
              rw [occurs_lWord_cons_of_indecomp hperm321 hind321] at hav
              cases b with
              | one =>
                exact Or.inl ⟨rest, rfl, by rw [lsize_cons, bsize] at hsz; omega, fun h => hav (Or.inr h)⟩
              | wrap σ =>
                have hσ0 : lsize σ = 0 := by
                  by_contra hne; exact hav (Or.inl ((h321_wrap σ).mpr hne))
                have hσnil : σ = [] := by
                  cases σ with
                  | nil => rfl
                  | cons x xs => have := bsize_pos x; rw [lsize_cons] at hσ0; omega
                have hsz' : lsize σ + 2 + lsize rest = m + 1 := by
                  rw [lsize_cons, bsize] at hsz; exact hsz
                refine Or.inr ⟨0, by omega, σ, rest, rfl, ?_, by omega, fun h => hav (Or.inr h)⟩
                simp [P2, hσnil]
          · rintro (⟨rest, rfl, hsz, hav⟩ | ⟨k, hk, σ, rest, rfl, hσ, hsz, hav⟩)
            · refine ⟨by rw [lsize_cons, bsize]; omega, ?_⟩
              rw [occurs_lWord_cons_of_indecomp hperm321 hind321]
              exact not_or.mpr ⟨h321_one, hav⟩
            · dsimp [P2] at hσ; split_ifs at hσ with hk0 <;> simp at hσ
              subst hk0; subst hσ
              refine ⟨by rw [lsize_cons, bsize]; simp; omega, ?_⟩
              rw [occurs_lWord_cons_of_indecomp hperm321 hind321]
              exact not_or.mpr ⟨by rw [h321_wrap]; simp [lsize], hav⟩)
      rw [hstep, ih m (by omega)]
      cases m with
      | zero => simp [fibSeq]
      | succ r =>
        rw [Finset.sum_range_succ']
        have hzero : ∑ k ∈ Finset.range r, (P2 (k + 1)).ncard * (avMList [3, 2, 1] (r - (k + 1))).ncard = 0 := by
          apply Finset.sum_eq_zero; intro k _; simp [P2]
        simp only [Nat.succ_sub_one] at hzero ⊢
        rw [hzero, zero_add]
        simp only [P2, ↓reduceIte, Set.ncard_singleton, one_mul, Nat.sub_zero, ih r (by omega)]
        rfl


lemma not_occurs_one_of_len_ge2 {k : ℕ} {pat : List ℕ}
    (hpat : pat.Perm (List.range' 1 k)) (hk : 2 ≤ k) :
    ¬ occurs pat (bWord MBlock.one) := by
  have hplen : pat.length = k := by have := hpat.length_eq; simpa using this
  rw [occurs_iff_strictMono hpat]
  rintro ⟨f, hmono, _⟩
  have h01 : (f ⟨0, by omega⟩).val < (f ⟨1, by omega⟩).val :=
    hmono (show (⟨0, by omega⟩ : Fin pat.length) < ⟨1, by omega⟩ by change 0 < 1; omega)
  have h1 : (f ⟨1, by omega⟩).val < (bWord MBlock.one).length := (f ⟨1, by omega⟩).isLt
  simp only [bWord, List.length_cons, List.length_nil] at h1
  omega

lemma avMList_132 (n : ℕ) : (avMList [1, 3, 2] n).ncard = fibSeq n := by
  have hperm132 : ([1, 3, 2] : List ℕ).Perm (List.range' 1 3) := by decide
  have hperm21 : ([2, 1] : List ℕ).Perm (List.range' 1 2) := by decide
  have hind21 : isSumIndecomp [2, 1] := by
    intro r hr1 hr2; simp [shiftWord] at hr2; interval_cases r
    exact ⟨⟨0, by decide⟩, by decide, by decide⟩
  have hcons : ∀ b rest, occurs [1, 3, 2] (lWord (b :: rest)) ↔
      occurs [1, 3, 2] (bWord b) ∨ occurs [2, 1] (lWord rest) := fun b rest =>
    occurs_lWord_cons_one_oplus hperm21 hind21 (by omega) b rest
  have hwrap : ∀ σ, occurs [1, 3, 2] (bWord (MBlock.wrap σ)) ↔ occurs [1, 3, 2] (lWord σ) :=
    fun σ => occurs_wrap_drop_ends hperm132 (by omega) (by simp) (by simp) σ
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact avMList_zero [1, 3, 2] (by decide)
    | m + 1 =>
      have hstep := avMList_block_step (n := m) (S := avMList [1, 3, 2] (m + 1))
        (Q1 := avMList [2, 1] m) (P2 := avMList [1, 3, 2]) (Q2 := avMList [2, 1])
        (avMList_finite _ _) (fun _ _ => avMList_finite _ _) (fun _ _ => avMList_finite _ _)
        (fun _ _ _ hσ => hσ.1)
        (by
          intro bs
          simp only [avMList, Set.mem_setOf_eq]
          constructor
          · rintro ⟨hsz, hav⟩
            cases bs with
            | nil => simp [lsize] at hsz
            | cons b rest =>
              rw [hcons] at hav
              cases b with
              | one =>
                exact Or.inl ⟨rest, rfl, by rw [lsize_cons, bsize] at hsz; omega, fun h => hav (Or.inr h)⟩
              | wrap σ =>
                have hsz' : lsize σ + 2 + lsize rest = m + 1 := by rw [lsize_cons, bsize] at hsz; exact hsz
                refine Or.inr ⟨lsize σ, by omega, σ, rest, rfl, ⟨rfl, ?_⟩, ⟨by omega, fun h => hav (Or.inr h)⟩⟩
                intro hocc; exact hav (Or.inl ((hwrap σ).mpr hocc))
          · rintro (⟨rest, rfl, hsz, hav⟩ | ⟨k, hk, σ, rest, rfl, ⟨hσsz, hσav⟩, ⟨hrsz, hrav⟩⟩)
            · refine ⟨by rw [lsize_cons, bsize]; omega, ?_⟩
              rw [hcons]; exact not_or.mpr ⟨not_occurs_one_of_len_ge2 hperm132 (by omega), hav⟩
            · refine ⟨by rw [lsize_cons, bsize]; change lsize σ + 2 + lsize rest = m + 1; omega, ?_⟩
              rw [hcons]; exact not_or.mpr ⟨by rw [hwrap]; exact hσav, hrav⟩)
      rw [hstep, avMList_21, fibSeq_sum_rec]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ih k (by omega), avMList_21, mul_one]

lemma avMList_213 (n : ℕ) : (avMList [2, 1, 3] n).ncard = fibSeq n := by
  have h := avMList_rc_eq (n := n) (k := 3) (pat := [1, 3, 2]) (by decide)
  change (avMList [2, 1, 3] n).ncard = (avMList [1, 3, 2] n).ncard at h
  rw [h, avMList_132]

lemma avMList_231 (n : ℕ) : (avMList [2, 3, 1] n).ncard = bCount n := by
  have hperm : ([2, 3, 1] : List ℕ).Perm (List.range' 1 3) := by decide
  have hind : isSumIndecomp [2, 3, 1] := by
    intro r hr1 hr2; simp [shiftWord] at hr2; interval_cases r
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨1, by decide⟩, by decide, by decide⟩
  have hwrap : ∀ σ, occurs [2, 3, 1] (bWord (MBlock.wrap σ)) ↔ occurs [1, 2] (lWord σ) :=
    fun σ => occurs_wrap_drop_right (by decide : ([1, 2] : List ℕ).Perm (List.range' 1 2)) (by omega) (by simp) σ
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact avMList_zero [2, 3, 1] (by decide)
    | m + 1 =>
      have hstep := avMList_block_step (n := m) (S := avMList [2, 3, 1] (m + 1))
        (Q1 := avMList [2, 3, 1] m) (P2 := avMList [1, 2]) (Q2 := avMList [2, 3, 1])
        (avMList_finite _ _) (fun _ _ => avMList_finite _ _) (fun _ _ => avMList_finite _ _)
        (fun _ _ _ hσ => hσ.1)
        (by
          intro bs; simp only [avMList, Set.mem_setOf_eq]
          constructor
          · rintro ⟨hsz, hav⟩
            cases bs with
            | nil => simp [lsize] at hsz
            | cons b rest =>
              rw [occurs_lWord_cons_of_indecomp hperm hind] at hav
              cases b with
              | one => exact Or.inl ⟨rest, rfl, by rw [lsize_cons, bsize] at hsz; omega, fun h => hav (Or.inr h)⟩
              | wrap σ =>
                have hsz' : lsize σ + 2 + lsize rest = m + 1 := by rw [lsize_cons, bsize] at hsz; exact hsz
                refine Or.inr ⟨lsize σ, by omega, σ, rest, rfl, ⟨rfl, ?_⟩, ⟨by omega, fun h => hav (Or.inr h)⟩⟩
                intro hocc; exact hav (Or.inl ((hwrap σ).mpr hocc))
          · rintro (⟨rest, rfl, hsz, hav⟩ | ⟨k, hk, σ, rest, rfl, ⟨hσsz, hσav⟩, ⟨hrsz, hrav⟩⟩)
            · refine ⟨by rw [lsize_cons, bsize]; omega, ?_⟩
              rw [occurs_lWord_cons_of_indecomp hperm hind]
              exact not_or.mpr ⟨not_occurs_one_of_len_ge2 hperm (by omega), hav⟩
            · refine ⟨by rw [lsize_cons, bsize]; change lsize σ + 2 + lsize rest = m + 1; omega, ?_⟩
              rw [occurs_lWord_cons_of_indecomp hperm hind]
              exact not_or.mpr ⟨by rw [hwrap]; exact hσav, hrav⟩)
      rw [hstep, ih m (by omega), bCount_sum_rec]
      congr 1
      refine Finset.sum_bij (fun k _ => m - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro b hb; rw [Finset.mem_range] at hb; exact ⟨m - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk; rw [Finset.mem_range] at hk; rw [avMList_12, one_mul, ih (m - 1 - k) (by omega)]

lemma avMList_312 (n : ℕ) : (avMList [3, 1, 2] n).ncard = bCount n := by
  have h := avMList_inv_eq (n := n) (k := 3) (pat := [2, 3, 1]) (patInv := [3, 1, 2])
    (by decide) (by decide) (by intro i; fin_cases i <;> decide)
  rw [h, avMList_231]

lemma avMList_2143 (n : ℕ) : (avMList [2, 1, 4, 3] n).ncard = bCount n := by
  have hperm : ([2, 1, 4, 3] : List ℕ).Perm (List.range' 1 4) := by decide
  have hperm21 : ([2, 1] : List ℕ).Perm (List.range' 1 2) := by decide
  have hind21 : isSumIndecomp [2, 1] := by
    intro r hr1 hr2; simp [shiftWord] at hr2; interval_cases r
    exact ⟨⟨0, by decide⟩, by decide, by decide⟩
  have hwrap : ∀ σ, occurs [2, 1, 4, 3] (bWord (MBlock.wrap σ)) ↔ occurs [2, 1, 4, 3] (lWord σ) :=
    fun σ => occurs_wrap_drop_ends hperm (by omega) (by simp) (by simp) σ
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact avMList_zero [2, 1, 4, 3] (by decide)
    | m + 1 =>
      have hstep := avMList_block_step (n := m) (S := avMList [2, 1, 4, 3] (m + 1))
        (Q1 := avMList [2, 1, 4, 3] m) (P2 := avMList [2, 1, 4, 3]) (Q2 := avMList [2, 1])
        (avMList_finite _ _) (fun _ _ => avMList_finite _ _) (fun _ _ => avMList_finite _ _)
        (fun _ _ _ hσ => hσ.1)
        (by
          intro bs; simp only [avMList, Set.mem_setOf_eq]
          constructor
          · rintro ⟨hsz, hav⟩
            cases bs with
            | nil => simp [lsize] at hsz
            | cons b rest =>
              cases b with
              | one =>
                have h1 := occurs_lWord_cons_two_one_oplus_one hperm21 rest
                change occurs [2, 1, 4, 3] (lWord (MBlock.one :: rest)) ↔ occurs [2, 1, 4, 3] (lWord rest) at h1
                rw [h1] at hav
                exact Or.inl ⟨rest, rfl, by rw [lsize_cons, bsize] at hsz; omega, hav⟩
              | wrap σ =>
                have h2 := occurs_lWord_cons_two_one_oplus_wrap hperm21 hind21 (by omega) σ rest
                change occurs [2, 1, 4, 3] (lWord (MBlock.wrap σ :: rest)) ↔
                  occurs [2, 1, 4, 3] (bWord (MBlock.wrap σ)) ∨ occurs [2, 1] (lWord rest) at h2
                rw [h2] at hav
                have hsz' : lsize σ + 2 + lsize rest = m + 1 := by rw [lsize_cons, bsize] at hsz; exact hsz
                refine Or.inr ⟨lsize σ, by omega, σ, rest, rfl, ⟨rfl, ?_⟩, ⟨by omega, fun h => hav (Or.inr h)⟩⟩
                intro hocc; exact hav (Or.inl ((hwrap σ).mpr hocc))
          · rintro (⟨rest, rfl, hsz, hav⟩ | ⟨k, hk, σ, rest, rfl, ⟨hσsz, hσav⟩, ⟨hrsz, hrav⟩⟩)
            · refine ⟨by rw [lsize_cons, bsize]; omega, ?_⟩
              have h1 := occurs_lWord_cons_two_one_oplus_one hperm21 rest
              change occurs [2, 1, 4, 3] (lWord (MBlock.one :: rest)) ↔ occurs [2, 1, 4, 3] (lWord rest) at h1
              rw [h1]; exact hav
            · refine ⟨by rw [lsize_cons, bsize]; change lsize σ + 2 + lsize rest = m + 1; omega, ?_⟩
              have h2 := occurs_lWord_cons_two_one_oplus_wrap hperm21 hind21 (by omega) σ rest
              change occurs [2, 1, 4, 3] (lWord (MBlock.wrap σ :: rest)) ↔
                occurs [2, 1, 4, 3] (bWord (MBlock.wrap σ)) ∨ occurs [2, 1] (lWord rest) at h2
              rw [h2]; exact not_or.mpr ⟨by rw [hwrap]; exact hσav, hrav⟩)
      rw [hstep, ih m (by omega), bCount_sum_rec]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk; rw [Finset.mem_range] at hk
      rw [ih k (by omega), avMList_21, mul_one]

lemma avMList_1432 (n : ℕ) : (avMList [1, 4, 3, 2] n).ncard = bCount n := by
  have hperm : ([1, 4, 3, 2] : List ℕ).Perm (List.range' 1 4) := by decide
  have hperm321 : ([3, 2, 1] : List ℕ).Perm (List.range' 1 3) := by decide
  have hind321 : isSumIndecomp [3, 2, 1] := by
    intro r hr1 hr2; simp [shiftWord] at hr2; interval_cases r
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
  have hcons : ∀ b rest, occurs [1, 4, 3, 2] (lWord (b :: rest)) ↔
      occurs [1, 4, 3, 2] (bWord b) ∨ occurs [3, 2, 1] (lWord rest) := fun b rest =>
    occurs_lWord_cons_one_oplus hperm321 hind321 (by omega) b rest
  have hwrap : ∀ σ, occurs [1, 4, 3, 2] (bWord (MBlock.wrap σ)) ↔ occurs [1, 4, 3, 2] (lWord σ) :=
    fun σ => occurs_wrap_drop_ends hperm (by omega) (by simp) (by simp) σ
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact avMList_zero [1, 4, 3, 2] (by decide)
    | m + 1 =>
      have hstep := avMList_block_step (n := m) (S := avMList [1, 4, 3, 2] (m + 1))
        (Q1 := avMList [3, 2, 1] m) (P2 := avMList [1, 4, 3, 2]) (Q2 := avMList [3, 2, 1])
        (avMList_finite _ _) (fun _ _ => avMList_finite _ _) (fun _ _ => avMList_finite _ _)
        (fun _ _ _ hσ => hσ.1)
        (by
          intro bs; simp only [avMList, Set.mem_setOf_eq]
          constructor
          · rintro ⟨hsz, hav⟩
            cases bs with
            | nil => simp [lsize] at hsz
            | cons b rest =>
              rw [hcons] at hav
              cases b with
              | one => exact Or.inl ⟨rest, rfl, by rw [lsize_cons, bsize] at hsz; omega, fun h => hav (Or.inr h)⟩
              | wrap σ =>
                have hsz' : lsize σ + 2 + lsize rest = m + 1 := by rw [lsize_cons, bsize] at hsz; exact hsz
                refine Or.inr ⟨lsize σ, by omega, σ, rest, rfl, ⟨rfl, ?_⟩, ⟨by omega, fun h => hav (Or.inr h)⟩⟩
                intro hocc; exact hav (Or.inl ((hwrap σ).mpr hocc))
          · rintro (⟨rest, rfl, hsz, hav⟩ | ⟨k, hk, σ, rest, rfl, ⟨hσsz, hσav⟩, ⟨hrsz, hrav⟩⟩)
            · refine ⟨by rw [lsize_cons, bsize]; omega, ?_⟩
              rw [hcons]; exact not_or.mpr ⟨not_occurs_one_of_len_ge2 hperm (by omega), hav⟩
            · refine ⟨by rw [lsize_cons, bsize]; change lsize σ + 2 + lsize rest = m + 1; omega, ?_⟩
              rw [hcons]; exact not_or.mpr ⟨by rw [hwrap]; exact hσav, hrav⟩)
      rw [hstep, avMList_321, bCount_fib_rec]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk; rw [Finset.mem_range] at hk
      rw [ih k (by omega), avMList_321]

lemma avMList_3241 (n : ℕ) : (avMList [3, 2, 4, 1] n).ncard = tSeq n := by
  have hperm : ([3, 2, 4, 1] : List ℕ).Perm (List.range' 1 4) := by decide
  have hind : isSumIndecomp [3, 2, 4, 1] := by
    intro r hr1 hr2; simp [shiftWord] at hr2; interval_cases r
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨2, by decide⟩, by decide, by decide⟩
  have hwrap : ∀ σ, occurs [3, 2, 4, 1] (bWord (MBlock.wrap σ)) ↔ occurs [2, 1, 3] (lWord σ) :=
    fun σ => occurs_wrap_drop_right (by decide : ([2, 1, 3] : List ℕ).Perm (List.range' 1 3)) (by omega) (by simp) σ
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact avMList_zero [3, 2, 4, 1] (by decide)
    | m + 1 =>
      have hstep := avMList_block_step (n := m) (S := avMList [3, 2, 4, 1] (m + 1))
        (Q1 := avMList [3, 2, 4, 1] m) (P2 := avMList [2, 1, 3]) (Q2 := avMList [3, 2, 4, 1])
        (avMList_finite _ _) (fun _ _ => avMList_finite _ _) (fun _ _ => avMList_finite _ _)
        (fun _ _ _ hσ => hσ.1)
        (by
          intro bs; simp only [avMList, Set.mem_setOf_eq]
          constructor
          · rintro ⟨hsz, hav⟩
            cases bs with
            | nil => simp [lsize] at hsz
            | cons b rest =>
              rw [occurs_lWord_cons_of_indecomp hperm hind] at hav
              cases b with
              | one => exact Or.inl ⟨rest, rfl, by rw [lsize_cons, bsize] at hsz; omega, fun h => hav (Or.inr h)⟩
              | wrap σ =>
                have hsz' : lsize σ + 2 + lsize rest = m + 1 := by rw [lsize_cons, bsize] at hsz; exact hsz
                refine Or.inr ⟨lsize σ, by omega, σ, rest, rfl, ⟨rfl, ?_⟩, ⟨by omega, fun h => hav (Or.inr h)⟩⟩
                intro hocc; exact hav (Or.inl ((hwrap σ).mpr hocc))
          · rintro (⟨rest, rfl, hsz, hav⟩ | ⟨k, hk, σ, rest, rfl, ⟨hσsz, hσav⟩, ⟨hrsz, hrav⟩⟩)
            · refine ⟨by rw [lsize_cons, bsize]; omega, ?_⟩
              rw [occurs_lWord_cons_of_indecomp hperm hind]
              exact not_or.mpr ⟨not_occurs_one_of_len_ge2 hperm (by omega), hav⟩
            · refine ⟨by rw [lsize_cons, bsize]; change lsize σ + 2 + lsize rest = m + 1; omega, ?_⟩
              rw [occurs_lWord_cons_of_indecomp hperm hind]
              exact not_or.mpr ⟨by rw [hwrap]; exact hσav, hrav⟩)
      rw [hstep, ih m (by omega), tSeq_fib_rec]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk; rw [Finset.mem_range] at hk
      rw [avMList_213, ih (m - 1 - k) (by omega)]

lemma avMList_2431 (n : ℕ) : (avMList [2, 4, 3, 1] n).ncard = tSeq n := by
  have h1 := avMList_inv_eq (n := n) (k := 4) (pat := [3, 2, 4, 1]) (patInv := [4, 2, 1, 3])
    (by decide) (by decide) (by intro i; fin_cases i <;> decide)
  have h2 := avMList_rc_eq (n := n) (k := 4) (pat := [4, 2, 1, 3]) (by decide)
  change (avMList [2, 4, 3, 1] n).ncard = (avMList [4, 2, 1, 3] n).ncard at h2
  rw [h2, h1, avMList_3241]

/-! numnumnum All 7 Table 3 orbit representatives = pellSeq n -/

lemma avMList_of_indec_bCount {k : ℕ} {pat inner : List ℕ}
    (hpat : pat.Perm (List.range' 1 k)) (hk : 2 ≤ k) (hind : isSumIndecomp pat)
    (hwrap : ∀ σ, occurs pat (bWord (MBlock.wrap σ)) ↔ occurs inner (lWord σ))
    (hinner : ∀ m, (avMList inner m).ncard = bCount m) :
    ∀ n, (avMList pat n).ncard = pellSeq n := by
  intro n
  have hne : pat ≠ [] := by intro h; subst h; have := hpat.length_eq; simp at this; omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact avMList_zero pat hne
    | m + 1 =>
      have hstep := avMList_block_step (n := m) (S := avMList pat (m + 1))
        (Q1 := avMList pat m) (P2 := avMList inner) (Q2 := avMList pat)
        (avMList_finite _ _) (fun _ _ => avMList_finite _ _) (fun _ _ => avMList_finite _ _)
        (fun _ _ _ hσ => hσ.1)
        (by
          intro bs; simp only [avMList, Set.mem_setOf_eq]
          constructor
          · rintro ⟨hsz, hav⟩
            cases bs with
            | nil => simp [lsize] at hsz
            | cons b rest =>
              rw [occurs_lWord_cons_of_indecomp hpat hind] at hav
              cases b with
              | one => exact Or.inl ⟨rest, rfl, by rw [lsize_cons, bsize] at hsz; omega, fun h => hav (Or.inr h)⟩
              | wrap σ =>
                have hsz' : lsize σ + 2 + lsize rest = m + 1 := by rw [lsize_cons, bsize] at hsz; exact hsz
                refine Or.inr ⟨lsize σ, by omega, σ, rest, rfl, ⟨rfl, ?_⟩, ⟨by omega, fun h => hav (Or.inr h)⟩⟩
                intro hocc; exact hav (Or.inl ((hwrap σ).mpr hocc))
          · rintro (⟨rest, rfl, hsz, hav⟩ | ⟨k', hk', σ, rest, rfl, ⟨hσsz, hσav⟩, ⟨hrsz, hrav⟩⟩)
            · refine ⟨by rw [lsize_cons, bsize]; omega, ?_⟩
              rw [occurs_lWord_cons_of_indecomp hpat hind]
              exact not_or.mpr ⟨not_occurs_one_of_len_ge2 hpat hk, hav⟩
            · refine ⟨by rw [lsize_cons, bsize]; change lsize σ + 2 + lsize rest = m + 1; omega, ?_⟩
              rw [occurs_lWord_cons_of_indecomp hpat hind]
              exact not_or.mpr ⟨by rw [hwrap]; exact hσav, hrav⟩)
      rw [hstep, ih m (by omega), pellSeq_block_rec]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr; rw [Finset.mem_range] at hr
      rw [hinner r, ih (m - 1 - r) (by omega)]

lemma avMList_orb1 (n : ℕ) : (avMList [3, 4, 2, 1] n).ncard = pellSeq n :=
  avMList_of_indec_bCount (k := 4) (inner := [2, 3, 1]) (by decide) (by omega)
    (by intro r hr1 hr2; simp [shiftWord] at hr2; interval_cases r
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨1, by decide⟩, by decide, by decide⟩)
    (fun σ => occurs_wrap_drop_right (by decide : ([2, 3, 1] : List ℕ).Perm (List.range' 1 3)) (by omega) (by simp) σ)
    avMList_231 n

lemma avMList_orb2 (n : ℕ) : (avMList [3, 2, 5, 4, 1] n).ncard = pellSeq n :=
  avMList_of_indec_bCount (k := 5) (inner := [2, 1, 4, 3]) (by decide) (by omega)
    (by intro r hr1 hr2; simp [shiftWord] at hr2; interval_cases r
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨2, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨2, by decide⟩, by decide, by decide⟩)
    (fun σ => occurs_wrap_drop_right (by decide : ([2, 1, 4, 3] : List ℕ).Perm (List.range' 1 4)) (by omega) (by simp) σ)
    avMList_2143 n

lemma avMList_orb3 (n : ℕ) : (avMList [5, 1, 4, 3, 2] n).ncard = pellSeq n :=
  avMList_of_indec_bCount (k := 5) (inner := [1, 4, 3, 2]) (by decide) (by omega)
    (by intro r hr1 hr2; simp [shiftWord] at hr2; interval_cases r
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩)
    (fun σ => occurs_wrap_drop_left (by decide : ([1, 4, 3, 2] : List ℕ).Perm (List.range' 1 4)) (by omega) (by simp) σ)
    avMList_1432 n

lemma avMList_orb7 (n : ℕ) : (avMList [5, 4, 2, 3, 1] n).ncard = pellSeq n :=
  avMList_of_indec_bCount (k := 5) (inner := [3, 1, 2]) (by decide) (by omega)
    (by intro r hr1 hr2; simp [shiftWord] at hr2; interval_cases r
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩)
    (fun σ => occurs_wrap_drop_both (by decide : ([3, 1, 2] : List ℕ).Perm (List.range' 1 3)) (by omega) σ)
    avMList_312 n

lemma avMList_orb5 (n : ℕ) : (avMList [2, 1, 5, 3, 4] n).ncard = pellSeq n := by
  have hperm : ([2, 1, 5, 3, 4] : List ℕ).Perm (List.range' 1 5) := by decide
  have hperm312 : ([3, 1, 2] : List ℕ).Perm (List.range' 1 3) := by decide
  have hind312 : isSumIndecomp [3, 1, 2] := by
    intro r hr1 hr2; simp [shiftWord] at hr2; interval_cases r
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
  have hwrap : ∀ σ, occurs [2, 1, 5, 3, 4] (bWord (MBlock.wrap σ)) ↔ occurs [2, 1, 5, 3, 4] (lWord σ) :=
    fun σ => occurs_wrap_drop_ends hperm (by omega) (by simp) (by simp) σ
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact avMList_zero [2, 1, 5, 3, 4] (by decide)
    | m + 1 =>
      have hstep := avMList_block_step (n := m) (S := avMList [2, 1, 5, 3, 4] (m + 1))
        (Q1 := avMList [2, 1, 5, 3, 4] m) (P2 := avMList [2, 1, 5, 3, 4]) (Q2 := avMList [3, 1, 2])
        (avMList_finite _ _) (fun _ _ => avMList_finite _ _) (fun _ _ => avMList_finite _ _)
        (fun _ _ _ hσ => hσ.1)
        (by
          intro bs; simp only [avMList, Set.mem_setOf_eq]
          constructor
          · rintro ⟨hsz, hav⟩
            cases bs with
            | nil => simp [lsize] at hsz
            | cons b rest =>
              cases b with
              | one =>
                have h1 := occurs_lWord_cons_two_one_oplus_one hperm312 rest
                change occurs [2, 1, 5, 3, 4] (lWord (MBlock.one :: rest)) ↔ occurs [2, 1, 5, 3, 4] (lWord rest) at h1
                rw [h1] at hav
                exact Or.inl ⟨rest, rfl, by rw [lsize_cons, bsize] at hsz; omega, hav⟩
              | wrap σ =>
                have h2 := occurs_lWord_cons_two_one_oplus_wrap hperm312 hind312 (by omega) σ rest
                change occurs [2, 1, 5, 3, 4] (lWord (MBlock.wrap σ :: rest)) ↔
                  occurs [2, 1, 5, 3, 4] (bWord (MBlock.wrap σ)) ∨ occurs [3, 1, 2] (lWord rest) at h2
                rw [h2] at hav
                have hsz' : lsize σ + 2 + lsize rest = m + 1 := by rw [lsize_cons, bsize] at hsz; exact hsz
                refine Or.inr ⟨lsize σ, by omega, σ, rest, rfl, ⟨rfl, ?_⟩, ⟨by omega, fun h => hav (Or.inr h)⟩⟩
                intro hocc; exact hav (Or.inl ((hwrap σ).mpr hocc))
          · rintro (⟨rest, rfl, hsz, hav⟩ | ⟨k, hk, σ, rest, rfl, ⟨hσsz, hσav⟩, ⟨hrsz, hrav⟩⟩)
            · refine ⟨by rw [lsize_cons, bsize]; omega, ?_⟩
              have h1 := occurs_lWord_cons_two_one_oplus_one hperm312 rest
              change occurs [2, 1, 5, 3, 4] (lWord (MBlock.one :: rest)) ↔ occurs [2, 1, 5, 3, 4] (lWord rest) at h1
              rw [h1]; exact hav
            · refine ⟨by rw [lsize_cons, bsize]; change lsize σ + 2 + lsize rest = m + 1; omega, ?_⟩
              have h2 := occurs_lWord_cons_two_one_oplus_wrap hperm312 hind312 (by omega) σ rest
              change occurs [2, 1, 5, 3, 4] (lWord (MBlock.wrap σ :: rest)) ↔
                occurs [2, 1, 5, 3, 4] (bWord (MBlock.wrap σ)) ∨ occurs [3, 1, 2] (lWord rest) at h2
              rw [h2]; exact not_or.mpr ⟨by rw [hwrap]; exact hσav, hrav⟩)
      rw [hstep, ih m (by omega), pellSeq_block_rec_rev]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk; rw [Finset.mem_range] at hk
      rw [ih k (by omega), avMList_312]

lemma avMList_of_one_oplus_tSeq {τ : List ℕ}
    (hτ : τ.Perm (List.range' 1 4)) (hτ_ind : isSumIndecomp τ)
    (hlast : 1 < (1 :: shiftWord 1 τ)[4]'(by have := hτ.length_eq; simp [shiftWord] at this ⊢; omega))
    (hτ_cnt : ∀ m, (avMList τ m).ncard = tSeq m) :
    ∀ n, (avMList (1 :: shiftWord 1 τ) n).ncard = pellSeq n := by
  intro n
  have hpat : (1 :: shiftWord 1 τ).Perm (List.range' 1 5) := by
    have hsh : (shiftWord 1 τ).Perm (List.range' 2 4) := by simpa using shiftWord_perm 1 4 hτ
    exact List.Perm.cons 1 hsh
  have hcons : ∀ b rest, occurs (1 :: shiftWord 1 τ) (lWord (b :: rest)) ↔
      occurs (1 :: shiftWord 1 τ) (bWord b) ∨ occurs τ (lWord rest) := fun b rest =>
    occurs_lWord_cons_one_oplus hτ hτ_ind (by omega) b rest
  have hwrap : ∀ σ, occurs (1 :: shiftWord 1 τ) (bWord (MBlock.wrap σ)) ↔ occurs (1 :: shiftWord 1 τ) (lWord σ) :=
    fun σ => occurs_wrap_drop_ends hpat (by omega) (by simp) hlast σ
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact avMList_zero _ (by simp)
    | m + 1 =>
      have hstep := avMList_block_step (n := m) (S := avMList (1 :: shiftWord 1 τ) (m + 1))
        (Q1 := avMList τ m) (P2 := avMList (1 :: shiftWord 1 τ)) (Q2 := avMList τ)
        (avMList_finite _ _) (fun _ _ => avMList_finite _ _) (fun _ _ => avMList_finite _ _)
        (fun _ _ _ hσ => hσ.1)
        (by
          intro bs; simp only [avMList, Set.mem_setOf_eq]
          constructor
          · rintro ⟨hsz, hav⟩
            cases bs with
            | nil => simp [lsize] at hsz
            | cons b rest =>
              rw [hcons] at hav
              cases b with
              | one => exact Or.inl ⟨rest, rfl, by rw [lsize_cons, bsize] at hsz; omega, fun h => hav (Or.inr h)⟩
              | wrap σ =>
                have hsz' : lsize σ + 2 + lsize rest = m + 1 := by rw [lsize_cons, bsize] at hsz; exact hsz
                refine Or.inr ⟨lsize σ, by omega, σ, rest, rfl, ⟨rfl, ?_⟩, ⟨by omega, fun h => hav (Or.inr h)⟩⟩
                intro hocc; exact hav (Or.inl ((hwrap σ).mpr hocc))
          · rintro (⟨rest, rfl, hsz, hav⟩ | ⟨k, hk, σ, rest, rfl, ⟨hσsz, hσav⟩, ⟨hrsz, hrav⟩⟩)
            · refine ⟨by rw [lsize_cons, bsize]; omega, ?_⟩
              rw [hcons]; exact not_or.mpr ⟨not_occurs_one_of_len_ge2 hpat (by omega), hav⟩
            · refine ⟨by rw [lsize_cons, bsize]; change lsize σ + 2 + lsize rest = m + 1; omega, ?_⟩
              rw [hcons]; exact not_or.mpr ⟨by rw [hwrap]; exact hσav, hrav⟩)
      rw [hstep, hτ_cnt m, pellSeq_tSeq_rec]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk; rw [Finset.mem_range] at hk
      rw [ih k (by omega), hτ_cnt (m - 1 - k)]

lemma avMList_orb4 (n : ℕ) : (avMList [1, 4, 3, 5, 2] n).ncard = pellSeq n :=
  avMList_of_one_oplus_tSeq (τ := [3, 2, 4, 1]) (by decide)
    (by intro r hr1 hr2; simp [shiftWord] at hr2; interval_cases r
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨2, by decide⟩, by decide, by decide⟩)
    (by decide) avMList_3241 n

lemma avMList_orb6 (n : ℕ) : (avMList [1, 3, 5, 4, 2] n).ncard = pellSeq n :=
  avMList_of_one_oplus_tSeq (τ := [2, 4, 3, 1]) (by decide)
    (by intro r hr1 hr2; simp [shiftWord] at hr2; interval_cases r
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨1, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨1, by decide⟩, by decide, by decide⟩)
    (by decide) avMList_2431 n

/-! numnumnum All 22 Table 3 involution classes = pellSeq n -/

lemma table3_inv_eq_pellSeq (n : ℕ) :
    ∀ pat ∈ table3, (involutionAvoiders n pat).ncard = pellSeq n := by
  intro pat hpat
  rw [involutionAvoiders_ncard_eq_avMList]
  simp only [table3, List.mem_cons, List.not_mem_nil, or_false] at hpat
  rcases hpat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact avMList_orb1 n
  · -- [4, 3, 1, 2] = rc [3, 4, 2, 1]
    have h := avMList_rc_eq (n := n) (k := 4) (pat := [3, 4, 2, 1]) (by decide)
    change (avMList [4, 3, 1, 2] n).ncard = _ at h; rw [h]; exact avMList_orb1 n
  · exact avMList_orb2 n
  · -- [5, 2, 1, 4, 3] = rc [3, 2, 5, 4, 1]
    have h := avMList_rc_eq (n := n) (k := 5) (pat := [3, 2, 5, 4, 1]) (by decide)
    change (avMList [5, 2, 1, 4, 3] n).ncard = _ at h; rw [h]; exact avMList_orb2 n
  · exact avMList_orb3 n
  · -- [4, 3, 2, 5, 1] = rc [5, 1, 4, 3, 2]
    have h := avMList_rc_eq (n := n) (k := 5) (pat := [5, 1, 4, 3, 2]) (by decide)
    change (avMList [4, 3, 2, 5, 1] n).ncard = _ at h; rw [h]; exact avMList_orb3 n
  · -- [2, 5, 4, 3, 1] = inv [5, 1, 4, 3, 2]
    have h := avMList_inv_eq (n := n) (k := 5) (pat := [5, 1, 4, 3, 2]) (patInv := [2, 5, 4, 3, 1])
      (by decide) (by decide) (by intro i; fin_cases i <;> decide)
    rw [h]; exact avMList_orb3 n
  · -- [5, 3, 2, 1, 4] = rc [2, 5, 4, 3, 1]
    have h1 := avMList_inv_eq (n := n) (k := 5) (pat := [5, 1, 4, 3, 2]) (patInv := [2, 5, 4, 3, 1])
      (by decide) (by decide) (by intro i; fin_cases i <;> decide)
    have h2 := avMList_rc_eq (n := n) (k := 5) (pat := [2, 5, 4, 3, 1]) (by decide)
    change (avMList [5, 3, 2, 1, 4] n).ncard = _ at h2; rw [h2, h1]; exact avMList_orb3 n
  · exact avMList_orb4 n
  · -- [1, 5, 3, 2, 4] = inv [1, 4, 3, 5, 2]
    have h := avMList_inv_eq (n := n) (k := 5) (pat := [1, 4, 3, 5, 2]) (patInv := [1, 5, 3, 2, 4])
      (by decide) (by decide) (by intro i; fin_cases i <;> decide)
    rw [h]; exact avMList_orb4 n
  · -- [4, 1, 3, 2, 5] = rc [1, 4, 3, 5, 2]
    have h := avMList_rc_eq (n := n) (k := 5) (pat := [1, 4, 3, 5, 2]) (by decide)
    change (avMList [4, 1, 3, 2, 5] n).ncard = _ at h; rw [h]; exact avMList_orb4 n
  · -- [2, 4, 3, 1, 5] = rc [1, 5, 3, 2, 4]
    have h1 := avMList_inv_eq (n := n) (k := 5) (pat := [1, 4, 3, 5, 2]) (patInv := [1, 5, 3, 2, 4])
      (by decide) (by decide) (by intro i; fin_cases i <;> decide)
    have h2 := avMList_rc_eq (n := n) (k := 5) (pat := [1, 5, 3, 2, 4]) (by decide)
    change (avMList [2, 4, 3, 1, 5] n).ncard = _ at h2; rw [h2, h1]; exact avMList_orb4 n
  · exact avMList_orb5 n
  · -- [2, 3, 1, 5, 4] = rc [2, 1, 5, 3, 4]
    have h := avMList_rc_eq (n := n) (k := 5) (pat := [2, 1, 5, 3, 4]) (by decide)
    change (avMList [2, 3, 1, 5, 4] n).ncard = _ at h; rw [h]; exact avMList_orb5 n
  · -- [2, 1, 4, 5, 3] = inv [2, 1, 5, 3, 4]
    have h := avMList_inv_eq (n := n) (k := 5) (pat := [2, 1, 5, 3, 4]) (patInv := [2, 1, 4, 5, 3])
      (by decide) (by decide) (by intro i; fin_cases i <;> decide)
    rw [h]; exact avMList_orb5 n
  · -- [3, 1, 2, 5, 4] = rc [2, 1, 4, 5, 3]
    have h1 := avMList_inv_eq (n := n) (k := 5) (pat := [2, 1, 5, 3, 4]) (patInv := [2, 1, 4, 5, 3])
      (by decide) (by decide) (by intro i; fin_cases i <;> decide)
    have h2 := avMList_rc_eq (n := n) (k := 5) (pat := [2, 1, 4, 5, 3]) (by decide)
    change (avMList [3, 1, 2, 5, 4] n).ncard = _ at h2; rw [h2, h1]; exact avMList_orb5 n
  · exact avMList_orb6 n
  · -- [1, 5, 2, 4, 3] = inv [1, 3, 5, 4, 2]
    have h := avMList_inv_eq (n := n) (k := 5) (pat := [1, 3, 5, 4, 2]) (patInv := [1, 5, 2, 4, 3])
      (by decide) (by decide) (by intro i; fin_cases i <;> decide)
    rw [h]; exact avMList_orb6 n
  · -- [4, 2, 1, 3, 5] = rc [1, 3, 5, 4, 2]
    have h := avMList_rc_eq (n := n) (k := 5) (pat := [1, 3, 5, 4, 2]) (by decide)
    change (avMList [4, 2, 1, 3, 5] n).ncard = _ at h; rw [h]; exact avMList_orb6 n
  · -- [3, 2, 4, 1, 5] = rc [1, 5, 2, 4, 3]
    have h1 := avMList_inv_eq (n := n) (k := 5) (pat := [1, 3, 5, 4, 2]) (patInv := [1, 5, 2, 4, 3])
      (by decide) (by decide) (by intro i; fin_cases i <;> decide)
    have h2 := avMList_rc_eq (n := n) (k := 5) (pat := [1, 5, 2, 4, 3]) (by decide)
    change (avMList [3, 2, 4, 1, 5] n).ncard = _ at h2; rw [h2, h1]; exact avMList_orb6 n
  · exact avMList_orb7 n
  · -- [5, 3, 4, 2, 1] = rc [5, 4, 2, 3, 1]
    have h := avMList_rc_eq (n := n) (k := 5) (pat := [5, 4, 2, 3, 1]) (by decide)
    change (avMList [5, 3, 4, 2, 1] n).ncard = _ at h; rw [h]; exact avMList_orb7 n

/-! Stage 4a: Sum-decomposition for Fishburn 321-avoiders -/

def osum (u v : List ℕ) : List ℕ := u ++ shiftWord u.length v

lemma isFishburn_osum (u v : List ℕ)
    (hu : u.Perm (List.range' 1 u.length)) (hv : v.Perm (List.range' 1 v.length)) :
    isFishburn (osum u v) ↔ isFishburn u ∧ isFishburn v := by
  have hu_mem : ∀ x ∈ u, 1 ≤ x ∧ x ≤ u.length := by
    intro x hx; have := hu.subset hx; rw [List.mem_range'] at this; omega
  have hv_mem : ∀ x ∈ v, 1 ≤ x ∧ x ≤ v.length := by
    intro x hx; have := hv.subset hx; rw [List.mem_range'] at this; omega
  have hlen : (osum u v).length = u.length + v.length := by
    simp [osum, shiftWord]
  have hgetD_lt : ∀ i, i < u.length → (osum u v).getD i 0 = u.getD i 0 := by
    intro i hi
    simp only [osum, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have hgetD_ge : ∀ i, u.length ≤ i → i < u.length + v.length →
      (osum u v).getD i 0 = v.getD (i - u.length) 0 + u.length := by
    intro i hi1 hi2
    have hlt : i - u.length < v.length := by omega
    simp only [osum, List.getD_eq_getElem?_getD, List.getElem?_append_right hi1,
      shiftWord, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.getD_some]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hij hj
      have h1 := h i j hij (by rw [hlen]; omega)
      rw [hgetD_lt i (by omega), hgetD_lt j hj, hgetD_lt (i + 1) (by omega)] at h1
      exact h1
    · intro i j hij hj
      have h1 := h (i + u.length) (j + u.length) (by omega) (by rw [hlen]; omega)
      rw [hgetD_ge (i + u.length) (by omega) (by omega),
          hgetD_ge (j + u.length) (by omega) (by omega),
          hgetD_ge (i + u.length + 1) (by omega) (by omega)] at h1
      have hs1 : i + u.length - u.length = i := by omega
      have hs2 : j + u.length - u.length = j := by omega
      have hs3 : i + u.length + 1 - u.length = i + 1 := by omega
      rw [hs1, hs2, hs3] at h1
      intro ⟨heq, hlt⟩; exact h1 ⟨by omega, by omega⟩
  · rintro ⟨huF, hvF⟩ i j hij hj
    rw [hlen] at hj
    by_cases hj_u : j < u.length
    · rw [hgetD_lt i (by omega), hgetD_lt j hj_u, hgetD_lt (i + 1) (by omega)]
      exact huF i j hij hj_u
    · by_cases hi_u : i < u.length
      · rw [hgetD_lt i hi_u, hgetD_ge j (by omega) hj]
        have hui : u.getD i 0 ≤ u.length := by
          rw [List.getD_eq_getElem _ _ hi_u]; exact (hu_mem _ (List.getElem_mem hi_u)).2
        have hvj : 1 ≤ v.getD (j - u.length) 0 := by
          have hlt : j - u.length < v.length := by omega
          rw [List.getD_eq_getElem _ _ hlt]; exact (hv_mem _ (List.getElem_mem hlt)).1
        intro ⟨heq, _⟩; omega
      · rw [hgetD_ge i (by omega) (by omega), hgetD_ge j (by omega) hj,
            hgetD_ge (i + 1) (by omega) (by omega)]
        have h1 := hvF (i - u.length) (j - u.length) (by omega) (by omega)
        have hs : i + 1 - u.length = i - u.length + 1 := by omega
        rw [hs]
        intro ⟨heq, hlt⟩; exact h1 ⟨by omega, by omega⟩

def fishburnIndec (k : ℕ) (pat : List ℕ) : Set (List ℕ) :=
  {w | w ∈ fishburnAvoiders k pat ∧ w ≠ [] ∧ isSumIndecomp w}

lemma fishburnAvoiders_finite (n : ℕ) (pat : List ℕ) : (fishburnAvoiders n pat).Finite := by
  let f : List ℕ → (Fin n → Fin (n + 1)) := fun w i =>
    if h : w.getD i.val 0 < n + 1 then ⟨w.getD i.val 0, h⟩ else ⟨0, Nat.zero_lt_succ n⟩
  apply Set.Finite.of_finite_image (f := f) (Set.toFinite _)
  intro w1 hw1 w2 hw2 heq
  have hl1 : w1.length = n := by rw [hw1.1.length_eq, List.length_range']
  have hl2 : w2.length = n := by rw [hw2.1.length_eq, List.length_range']
  apply List.ext_getElem (hl1.trans hl2.symm)
  intro i hi1 hi2
  have h1m : w1[i] < n + 1 := by
    have := hw1.1.subset (List.getElem_mem hi1); rw [List.mem_range'] at this; omega
  have h2m : w2[i] < n + 1 := by
    have := hw2.1.subset (List.getElem_mem hi2); rw [List.mem_range'] at this; omega
  have hfi := congrFun heq ⟨i, by omega⟩
  simp only [f, List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2,
    dif_pos h1m, dif_pos h2m, Fin.mk.injEq] at hfi
  exact hfi

lemma fishburnIndec_finite (k : ℕ) (pat : List ℕ) : (fishburnIndec k pat).Finite :=
  (fishburnAvoiders_finite k pat).subset (fun _ hw => hw.1)

lemma perm_take_drop_split {w : List ℕ} {n r : ℕ}
    (hw : w.Perm (List.range' 1 n)) (hr1 : 1 ≤ r) (hr2 : r ≤ n)
    (hclosed : ∀ i : Fin w.length, i.val < r → w[i] ≤ r) :
    (w.take r).Perm (List.range' 1 r) ∧
    ((w.drop r).map (· - r)).Perm (List.range' 1 (n - r)) ∧
    w = osum (w.take r) ((w.drop r).map (· - r)) := by
  have hwlen : w.length = n := by rw [hw.length_eq, List.length_range']
  have hnodup : w.Nodup := hw.nodup_iff.mpr List.nodup_range'
  have hw_mem : ∀ x ∈ w, 1 ≤ x ∧ x ≤ n := by
    intro x hx; have := hw.subset hx; rw [List.mem_range'] at this; omega
  have htlen : (w.take r).length = r := by rw [List.length_take]; omega
  have htnodup : (w.take r).Nodup := hnodup.sublist (List.take_sublist r w)
  have ht_sub : ∀ x ∈ w.take r, x ∈ List.range' 1 r := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [htlen] at hi
    rw [List.getElem_take, List.mem_range']
    have hiw : i < w.length := by omega
    have h1 := (hw_mem _ (List.getElem_mem hiw)).1
    have h2 := hclosed ⟨i, hiw⟩ hi
    simp only [Fin.getElem_fin] at h2
    exact ⟨w[i] - 1, by omega, by omega⟩
  have ht_perm : (w.take r).Perm (List.range' 1 r) := by
    refine (List.perm_ext_iff_of_nodup htnodup List.nodup_range').mpr ?_
    intro x; constructor
    · exact ht_sub x
    · intro hx
      by_contra hnot
      have hcard : (w.take r).toFinset.card ≤ ((List.range' 1 r).toFinset.erase x).card := by
        apply Finset.card_le_card
        intro y hy
        rw [List.mem_toFinset] at hy
        rw [Finset.mem_erase, List.mem_toFinset]
        exact ⟨fun h => hnot (h ▸ hy), ht_sub y hy⟩
      have hmem_fs : x ∈ (List.range' 1 r).toFinset := by rw [List.mem_toFinset]; exact hx
      rw [List.toFinset_card_of_nodup htnodup, Finset.card_erase_of_mem hmem_fs,
          List.toFinset_card_of_nodup List.nodup_range', List.length_range', htlen] at hcard
      omega
  have hdrop_gt : ∀ x ∈ w.drop r, r < x := by
    intro x hx
    by_contra hle; push_neg at hle
    have hx1 : 1 ≤ x := (hw_mem x (List.mem_of_mem_drop hx)).1
    have hxin : x ∈ w.take r := ht_perm.mem_iff.mpr (by rw [List.mem_range']; exact ⟨x - 1, by omega, by omega⟩)
    have hsp : w = w.take r ++ w.drop r := (List.take_append_drop r w).symm
    rw [hsp, List.nodup_append] at hnodup
    exact hnodup.2.2 x hxin x hx rfl
  have hdrop_perm : (w.drop r).Perm (List.range' (r + 1) (n - r)) := by
    have hrange : List.range' 1 n = List.range' 1 r ++ List.range' (r + 1) (n - r) := by
      have h := List.range'_append (s := 1) (m := r) (n := n - r) (step := 1)
      simp only [one_mul, show r + (n - r) = n by omega, show 1 + r = r + 1 by omega] at h
      exact h.symm
    have h1 : (w.take r ++ w.drop r).Perm (List.range' 1 r ++ List.range' (r + 1) (n - r)) := by
      rw [List.take_append_drop, ← hrange]; exact hw
    have h2 : (List.range' 1 r ++ w.drop r).Perm (List.range' 1 r ++ List.range' (r + 1) (n - r)) :=
      (ht_perm.symm.append_right (w.drop r)).trans h1
    exact (List.perm_append_left_iff (List.range' 1 r)).mp h2
  have hd_perm : ((w.drop r).map (· - r)).Perm (List.range' 1 (n - r)) := by
    have hmap := hdrop_perm.map (· - r)
    have hrg : (List.range' (r + 1) (n - r)).map (· - r) = List.range' 1 (n - r) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp; omega
    rw [hrg] at hmap; exact hmap
  have hcat : w = osum (w.take r) ((w.drop r).map (· - r)) := by
    simp only [osum, shiftWord, htlen, List.map_map]
    have hmap_id : (w.drop r).map ((fun x => x + r) ∘ (· - r)) = w.drop r := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, Function.comp_apply]
      have := hdrop_gt _ (List.getElem_mem hi2); omega
    rw [hmap_id, List.take_append_drop]
  exact ⟨ht_perm, hd_perm, hcat⟩

lemma osum_indec_injective {u1 v1 u2 v2 : List ℕ}
    (hu1 : u1.Perm (List.range' 1 u1.length)) (hu2 : u2.Perm (List.range' 1 u2.length))
    (hne1 : u1 ≠ []) (hne2 : u2 ≠ [])
    (hi1 : isSumIndecomp u1) (hi2 : isSumIndecomp u2)
    (heq : osum u1 v1 = osum u2 v2) : u1 = u2 ∧ v1 = v2 := by
  have hlen_eq : u1.length = u2.length := by
    by_contra hne
    wlog hlt : u1.length < u2.length generalizing u1 v1 u2 v2
    · exact this hu2 hu1 hne2 hne1 hi2 hi1 heq.symm (Ne.symm hne) (by omega)
    have h1 : 1 ≤ u1.length := by
      cases u1 with
      | nil => exact absurd rfl hne1
      | cons _ _ => simp
    obtain ⟨i, hi_lt, hi_gt⟩ := hi2 u1.length h1 hlt
    have hget : u2[i.val] = u1[i.val]'(by omega) := by
      have hL : (osum u2 v2)[i.val]'(by simp [osum]; omega) = u2[i.val] := by
        simp [osum, List.getElem_append_left i.isLt]
      have hR : (osum u1 v1)[i.val]'(by simp [osum]; omega) = u1[i.val]'(by omega) := by
        simp [osum, List.getElem_append_left hi_lt]
      rw [← hL, ← hR]; simp only [heq]
    have hmem : u1[i.val]'(by omega) ∈ List.range' 1 u1.length :=
      hu1.subset (List.getElem_mem _)
    rw [List.mem_range'] at hmem
    have : u2[i] = u2[i.val] := rfl
    omega
  have hu_eq : u1 = u2 := by
    have h1 : (osum u1 v1).take u1.length = u1 := by simp [osum]
    have h2 : (osum u2 v2).take u2.length = u2 := by simp [osum]
    rw [← h1, heq, hlen_eq, h2]
  subst hu_eq
  have hv_eq : shiftWord u1.length v1 = shiftWord u1.length v2 := by
    simp only [osum] at heq
    exact List.append_cancel_left heq
  have hv : v1 = v2 := by
    have h1 : (shiftWord u1.length v1).map (· - u1.length) = v1 := by
      simp [shiftWord, List.map_map, Function.comp_def]
    have h2 : (shiftWord u1.length v2).map (· - u1.length) = v2 := by
      simp [shiftWord, List.map_map, Function.comp_def]
    rw [← h1, hv_eq, h2]
  exact ⟨rfl, hv⟩

lemma fishburnAvoiders_zero (pat : List ℕ) (hpat : pat ≠ []) :
    (fishburnAvoiders 0 pat).ncard = 1 := by
  have heq : fishburnAvoiders 0 pat = {[]} := by
    ext w; simp only [fishburnAvoiders, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hw; exact List.perm_nil.mp hw.1
    · rintro rfl
      refine ⟨List.Perm.refl _, fun i j hij hj => by simp at hj, ?_, ?_⟩
      · rintro ⟨vals, _, hmem, _⟩
        have := hmem 1 (by decide) (by decide)
        simp at this
      · rintro ⟨vals, _, _, hsub⟩
        have := hsub.length_le; simp at this
        exact hpat this
  rw [heq, Set.ncard_singleton]

lemma fishburnAvoiders_eq_pellSeq_of_indec (pat : List ℕ) {m : ℕ}
    (hperm : pat.Perm (List.range' 1 m)) (hm : 1 ≤ m) (hindec : isSumIndecomp pat)
    (hindec_card : ∀ k, 1 ≤ k → (fishburnIndec k pat).ncard = indecCount k) :
    ∀ n, (fishburnAvoiders n pat).ncard = pellSeq n := by
  have hpat_ne : pat ≠ [] := by
    intro h; have := hperm.length_eq; rw [h, List.length_nil, List.length_range'] at this; omega
  have h321_perm : ([3, 2, 1] : List ℕ).Perm (List.range' 1 3) := by decide
  have h321_indec : isSumIndecomp [3, 2, 1] := by
    intro r hr1 hr2; simp only [List.length_cons, List.length_nil] at hr2; interval_cases r
    · exact ⟨⟨0, by decide⟩, by decide, by simp⟩
    · exact ⟨⟨0, by decide⟩, by decide, by simp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [fishburnAvoiders_zero pat hpat_ne]; rfl
    | succ n =>
      rw [pellSeq_sum_rec]
      let piece : ℕ → Set (List ℕ) := fun k =>
        (fun p : List ℕ × List ℕ => osum p.1 p.2) ''
          (fishburnIndec (k + 1) pat ×ˢ fishburnAvoiders (n - k) pat)
      have hunion : fishburnAvoiders (n + 1) pat =
          ⋃ k ∈ (Finset.range (n + 1) : Set ℕ), piece k := by
        ext w; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, piece, Set.mem_image,
          Set.mem_prod, Prod.exists]
        constructor
        · intro hw
          have hwlen : w.length = n + 1 := by rw [hw.1.length_eq, List.length_range']
          have hex : ∃ r, 1 ≤ r ∧ r ≤ n + 1 ∧ ∀ i : Fin w.length, i.val < r → w[i] ≤ r := by
            refine ⟨n + 1, by omega, le_refl _, fun i _ => ?_⟩
            have hmem := hw.1.subset (List.getElem_mem i.isLt)
            rw [List.mem_range'] at hmem; rcases hmem with ⟨_, _, heq⟩
            simp only [Fin.getElem_fin]; omega
          let r := Nat.find hex
          have hr_spec := Nat.find_spec hex
          have hr1 : 1 ≤ r := hr_spec.1
          have hr2 : r ≤ n + 1 := hr_spec.2.1
          have hr_closed : ∀ i : Fin w.length, i.val < r → w[i] ≤ r := hr_spec.2.2
          obtain ⟨hu_perm, hv_perm, hcat⟩ := perm_take_drop_split hw.1 hr1 hr2 hr_closed
          let u := w.take r
          let v := (w.drop r).map (· - r)
          have hulen : u.length = r := by simp [u, List.length_take, hwlen]; omega
          have hvlen : v.length = n + 1 - r := by simp [v, List.length_drop, hwlen]
          have hu_ne : u ≠ [] := by intro h; simp [h] at hulen; omega
          have hu_indec : isSumIndecomp u := by
            intro s hs1 hs2
            rw [hulen] at hs2
            have hnot := Nat.find_min hex hs2
            push_neg at hnot
            obtain ⟨i, hi1, hi2⟩ := hnot hs1 (by omega)
            refine ⟨⟨i.val, by omega⟩, hi1, ?_⟩
            simp only [u, Fin.getElem_fin, List.getElem_take]
            exact hi2
          have hu_perm' : u.Perm (List.range' 1 u.length) := by rw [hulen]; exact hu_perm
          have hv_perm' : v.Perm (List.range' 1 v.length) := by rw [hvlen]; exact hv_perm
          have hu_le : ∀ x ∈ u, x ≤ u.length := fun x hx => by
            have := hu_perm'.subset hx; rw [List.mem_range'] at this; omega
          have hv_ge : ∀ x ∈ v, 1 ≤ x := fun x hx => by
            have := hv_perm'.subset hx; rw [List.mem_range'] at this; omega
          have hF := (isFishburn_osum u v hu_perm' hv_perm').mp (hcat ▸ hw.2.1)
          have hcat' : w = u ++ shiftWord u.length v := hcat
          have h321 := (occurs_osum_of_indecomp h321_perm h321_indec hu_le hv_ge).not.mp
            (hcat' ▸ hw.2.2.1)
          have hpat_av := (occurs_osum_of_indecomp hperm hindec hu_le hv_ge).not.mp
            (hcat' ▸ hw.2.2.2)
          push_neg at h321 hpat_av
          refine ⟨r - 1, by omega, u, v, ⟨⟨?_, hu_ne, hu_indec⟩, ?_⟩, hcat.symm⟩
          · refine ⟨by rw [show r - 1 + 1 = r by omega]; exact hu_perm, hF.1, h321.1, hpat_av.1⟩
          · refine ⟨by rw [show n - (r - 1) = n + 1 - r by omega]; exact hv_perm, hF.2, h321.2, hpat_av.2⟩
        · rintro ⟨k, hk, u, v, ⟨⟨hu, hu_ne, hu_ind⟩, hv⟩, rfl⟩
          have hulen : u.length = k + 1 := by rw [hu.1.length_eq, List.length_range']
          have hvlen : v.length = n - k := by rw [hv.1.length_eq, List.length_range']
          have hu_perm' : u.Perm (List.range' 1 u.length) := by rw [hulen]; exact hu.1
          have hv_perm' : v.Perm (List.range' 1 v.length) := by rw [hvlen]; exact hv.1
          have hu_le : ∀ x ∈ u, x ≤ u.length := fun x hx => by
            have := hu_perm'.subset hx; rw [List.mem_range'] at this; omega
          have hv_ge : ∀ x ∈ v, 1 ≤ x := fun x hx => by
            have := hv_perm'.subset hx; rw [List.mem_range'] at this; omega
          refine ⟨?_, (isFishburn_osum u v hu_perm' hv_perm').mpr ⟨hu.2.1, hv.2.1⟩, ?_, ?_⟩
          · simp only [osum, shiftWord, hulen]
            have h1 : (u ++ v.map (· + (k + 1))).Perm
                (List.range' 1 (k + 1) ++ (List.range' 1 (n - k)).map (· + (k + 1))) :=
              hu.1.append (hv.1.map _)
            have h2 : (List.range' 1 (n - k)).map (fun x => x + (k + 1)) = List.range' (k + 2) (n - k) := by
              apply List.ext_getElem; · simp
              · intro i hi1 hi2; simp; omega
            have h3 : List.range' 1 (k + 1) ++ List.range' (k + 2) (n - k) = List.range' 1 (n + 1) := by
              have h := List.range'_append (s := 1) (m := k + 1) (n := n - k) (step := 1)
              simp only [one_mul, show 1 + (k + 1) = k + 2 by omega,
                show k + 1 + (n - k) = n + 1 by omega] at h
              exact h
            rw [h2, h3] at h1; exact h1
          · rw [osum, occurs_osum_of_indecomp h321_perm h321_indec hu_le hv_ge]
            push_neg; exact ⟨hu.2.2.1, hv.2.2.1⟩
          · rw [osum, occurs_osum_of_indecomp hperm hindec hu_le hv_ge]
            push_neg; exact ⟨hu.2.2.2, hv.2.2.2⟩
      have hfin_piece : ∀ k ∈ Finset.range (n + 1), (piece k).Finite := fun k _ =>
        ((fishburnIndec_finite (k + 1) pat).prod (fishburnAvoiders_finite (n - k) pat)).image _
      have hdisj_piece : ∀ k1 ∈ Finset.range (n + 1), ∀ k2 ∈ Finset.range (n + 1), k1 ≠ k2 →
          Disjoint (piece k1) (piece k2) := by
        intro k1 _ k2 _ hne
        rw [Set.disjoint_left]
        rintro w ⟨⟨u1, v1⟩, h1, rfl⟩ ⟨⟨u2, v2⟩, h2, heq⟩
        have hu1l : u1.length = k1 + 1 := by rw [h1.1.1.1.length_eq, List.length_range']
        have hu2l : u2.length = k2 + 1 := by rw [h2.1.1.1.length_eq, List.length_range']
        obtain ⟨hu, _⟩ := osum_indec_injective
          (by rw [hu1l]; exact h1.1.1.1) (by rw [hu2l]; exact h2.1.1.1)
          h1.1.2.1 h2.1.2.1 h1.1.2.2 h2.1.2.2 heq.symm
        have hlen_eq := congrArg List.length hu; simp only [hu1l, hu2l] at hlen_eq; exact hne (by omega)
      rw [hunion, ncard_biUnion_finset (Finset.range (n + 1)) piece hfin_piece hdisj_piece]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hinj : Set.InjOn (fun p : List ℕ × List ℕ => osum p.1 p.2)
            (fishburnIndec (k + 1) pat ×ˢ fishburnAvoiders (n - k) pat) := by
          rintro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
          have hu1l : u1.length = k + 1 := by rw [h1.1.1.1.length_eq, List.length_range']
          have hu2l : u2.length = k + 1 := by rw [h2.1.1.1.length_eq, List.length_range']
          obtain ⟨hu, hv⟩ := osum_indec_injective
            (by rw [hu1l]; exact h1.1.1.1) (by rw [hu2l]; exact h2.1.1.1)
            h1.1.2.1 h2.1.2.1 h1.1.2.2 h2.1.2.2 heq
          exact Prod.ext hu hv
      rw [Set.ncard_image_iff ((fishburnIndec_finite (k + 1) pat).prod (fishburnAvoiders_finite (n - k) pat)) |>.mpr hinj, Set.ncard_prod,
            hindec_card (k + 1) (by omega), ih (n - k) (by omega)]


/-! Shared structural lemmas for Fishburn indecomposables -/

def isLRM (w : List ℕ) (i : Fin w.length) : Prop :=
  ∀ j : Fin w.length, j.val < i.val → w[j] < w[i]

lemma nonLRM_strictMono {w : List ℕ} {k : ℕ}
    (hperm : w.Perm (List.range' 1 k)) (h321 : ¬ occurs [3, 2, 1] w)
    {i j : Fin w.length} (hij : i.val < j.val) (hi : ¬ isLRM w i) (hj : ¬ isLRM w j) :
    w[i] < w[j] := by
  have hnodup : w.Nodup := hperm.nodup_iff.mpr List.nodup_range'
  unfold isLRM at hi; push_neg at hi
  obtain ⟨p, hpi, hwp⟩ := hi
  have hpne : w[p] ≠ w[i] := fun h => by
    have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
  have hpi_lt : w[i] < w[p] := lt_of_le_of_ne hwp hpne.symm
  have hij_ne : w[i] ≠ w[j] := fun h => by
    have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
  by_contra hge; push_neg at hge
  have hji_lt : w[j] < w[i] := lt_of_le_of_ne hge hij_ne.symm
  apply h321
  rw [occurs_iff_strictMono (by decide : ([3, 2, 1] : List ℕ).Perm (List.range' 1 3))]
  refine ⟨fun idx => match idx.val with | 0 => p | 1 => i | _ => j, ?_, ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp only [Fin.lt_def] at hab ⊢ <;> omega
  · simp only [Fin.getElem_fin] at hpi_lt hji_lt
    intro a b hab; fin_cases a <;> fin_cases b <;> simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hab ⊢ <;> omega

lemma fishburn_indec_small_1 (pat : List ℕ) (hlen : 2 ≤ pat.length) :
    (fishburnIndec 1 pat).ncard = 1 := by
  have heq : fishburnIndec 1 pat = {[1]} := by
    ext w; simp only [fishburnIndec, fishburnAvoiders, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hw; exact List.perm_singleton.mp hw.1.1
    · rintro rfl
      refine ⟨⟨List.Perm.refl _, fun i j hij hj => by simp at hj; omega, ?_, ?_⟩,
        by simp, fun r hr1 hr2 => by simp at hr2; omega⟩
      · rintro ⟨vals, _, _, hsub⟩; have := hsub.length_le; simp at this
      · rintro ⟨vals, _, _, hsub⟩; have := hsub.length_le; simp at this; omega
  rw [heq, Set.ncard_singleton]

lemma fishburn_indec_small_2 (pat : List ℕ) (hlen : 3 ≤ pat.length) :
    (fishburnIndec 2 pat).ncard = 1 := by
  have heq : fishburnIndec 2 pat = {[2, 1]} := by
    ext w; simp only [fishburnIndec, fishburnAvoiders, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hw
      have hlen2 : w.length = 2 := by rw [hw.1.1.length_eq]; rfl
      rcases w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen2
      have ha : a ∈ List.range' 1 2 := hw.1.1.subset (by simp)
      have hb : b ∈ List.range' 1 2 := hw.1.1.subset (by simp)
      have hnd : [a, b].Nodup := hw.1.1.nodup_iff.mpr List.nodup_range'
      simp only [List.mem_range', List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb hnd
      have hcases : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso
        obtain ⟨i, hi1, hi2⟩ := hw.2.2 1 (by decide) (by decide)
        fin_cases i <;> simp_all
      · rfl
    · rintro rfl
      refine ⟨⟨by decide, fun i j hij hj => by simp at hj; omega, ?_, ?_⟩,
        by simp, ?_⟩
      · rintro ⟨vals, _, _, hsub⟩; have := hsub.length_le; simp at this
      · rintro ⟨vals, _, _, hsub⟩; have := hsub.length_le; simp at this; omega
      · intro r hr1 hr2; simp at hr2; interval_cases r
        exact ⟨⟨0, by decide⟩, by decide, by simp⟩
  rw [heq, Set.ncard_singleton]

lemma fishburn_indec_small_3 (pat : List ℕ) (hlen : 4 ≤ pat.length) :
    (fishburnIndec 3 pat).ncard = 1 := by
  have heq : fishburnIndec 3 pat = {[3, 1, 2]} := by
    ext w; simp only [fishburnIndec, fishburnAvoiders, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hw
      have hlen3 : w.length = 3 := by rw [hw.1.1.length_eq]; rfl
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen3
      have ha : a ∈ List.range' 1 3 := hw.1.1.subset (by simp)
      have hb : b ∈ List.range' 1 3 := hw.1.1.subset (by simp)
      have hc : c ∈ List.range' 1 3 := hw.1.1.subset (by simp)
      have hnd : [a, b, c].Nodup := hw.1.1.nodup_iff.mpr List.nodup_range'
      simp only [List.mem_range', List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb hc hnd
      have hcases : (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨
          (a = 3 ∧ b = 2 ∧ c = 1) ∨ (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 3 ∧ c = 2) := by omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exfalso; obtain ⟨i, hi1, hi2⟩ := hw.2.2 1 (by decide) (by decide)
        fin_cases i <;> simp_all
      · exfalso; obtain ⟨i, hi1, hi2⟩ := hw.2.2 2 (by decide) (by decide)
        fin_cases i <;> simp_all
      · exfalso; exact hw.1.2.1 0 2 (by decide) (by decide) (by decide)
      · exfalso; apply hw.1.2.2.1
        exact ⟨id, fun r _ _ => by dsimp; omega, fun r hr1 hr2 => by simp at hr2; interval_cases r <;> decide,
          by simp⟩
      · rfl
      · exfalso; obtain ⟨i, hi1, hi2⟩ := hw.2.2 1 (by decide) (by decide)
        fin_cases i <;> simp_all
    · rintro rfl
      refine ⟨⟨by decide, ?_, ?_, ?_⟩, by simp, ?_⟩
      · intro i j hij hj; simp at hj
        have hi : i < 2 := by omega
        interval_cases i <;> interval_cases j <;> decide
      · rw [occurs_iff_strictMono (by decide : ([3, 2, 1] : List ℕ).Perm (List.range' 1 3))]
        rintro ⟨f, hmono, hord⟩
        have h01 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val :=
          hmono (show (⟨0, by decide⟩ : Fin 3) < ⟨1, by decide⟩ by decide)
        have h12 : (f ⟨1, by decide⟩).val < (f ⟨2, by decide⟩).val :=
          hmono (show (⟨1, by decide⟩ : Fin 3) < ⟨2, by decide⟩ by decide)
        have h2lt : (f ⟨2, by decide⟩).val < 3 := (f ⟨2, by decide⟩).isLt
        have hf1 : (f ⟨1, by decide⟩).val = 1 := by omega
        have hf2 : (f ⟨2, by decide⟩).val = 2 := by omega
        have h := hord ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)
        have h1v : ([3, 1, 2] : List ℕ)[f ⟨1, by decide⟩] = 1 := by
          simp only [Fin.getElem_fin, hf1]; rfl
        have h2v : ([3, 1, 2] : List ℕ)[f ⟨2, by decide⟩] = 2 := by
          simp only [Fin.getElem_fin, hf2]; rfl
        rw [h1v, h2v] at h; omega
      · rintro ⟨vals, _, _, hsub⟩; have := hsub.length_le; simp at this; omega
      · intro r hr1 hr2; simp at hr2; interval_cases r
        · exact ⟨⟨0, by decide⟩, by decide, by simp⟩
        · exact ⟨⟨0, by decide⟩, by decide, by simp⟩
  rw [heq, Set.ncard_singleton]

lemma fishburn_indec_head_ge3_and_snd_eq1 {w : List ℕ} {k : ℕ} (hk : 3 ≤ k)
    (hperm : w.Perm (List.range' 1 k)) (hF : isFishburn w)
    (h321 : ¬ occurs [3, 2, 1] w) (hind : isSumIndecomp w) :
    3 ≤ w[0]'(by rw [hperm.length_eq, List.length_range']; omega) ∧
    w[1]'(by rw [hperm.length_eq, List.length_range']; omega) = 1 := by
  have hwlen : w.length = k := by rw [hperm.length_eq, List.length_range']
  have hnodup : w.Nodup := hperm.nodup_iff.mpr List.nodup_range'
  have hw_mem : ∀ x ∈ w, 1 ≤ x ∧ x ≤ k := by
    intro x hx; have := hperm.subset hx; rw [List.mem_range'] at this; omega
  have hw0_ge3 : 3 ≤ w[0]'(by omega) := by
    have hw0_ge1 := (hw_mem _ (List.getElem_mem (by omega : 0 < w.length))).1
    have hne1 : w[0]'(by omega) ≠ 1 := by
      intro h1
      obtain ⟨i, hi1, hi2⟩ := hind 1 (by omega) (by omega)
      have hi0 : i.val = 0 := by omega
      have : w[i] = w[0]'(by omega) := by simp [Fin.getElem_fin, hi0]
      omega
    have hne2 : w[0]'(by omega) ≠ 2 := by
      intro h2
      have h1in : 1 ∈ w := hperm.mem_iff.mpr (by rw [List.mem_range']; exact ⟨0, by omega, by omega⟩)
      rw [List.mem_iff_getElem] at h1in
      obtain ⟨j, hj, hwj⟩ := h1in
      have hjne0 : j ≠ 0 := fun h => by subst h; omega
      by_cases hj1 : j = 1
      · subst hj1
        obtain ⟨i, hi1, hi2⟩ := hind 2 (by omega) (by omega)
        have : i.val = 0 ∨ i.val = 1 := by omega
        rcases this with h | h
        · have : w[i] = w[0]'(by omega) := by simp [Fin.getElem_fin, h]
          omega
        · have : w[i] = w[1]'(by omega) := by simp [Fin.getElem_fin, h]
          omega
      · have hF0 := hF 0 j (by omega) hj
        simp only [List.getD_eq_getElem _ _ (by omega : 0 < w.length),
          List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega : 1 < w.length)] at hF0
        have hw1_ge1 := (hw_mem _ (List.getElem_mem (by omega : 1 < w.length))).1
        have hw1_ne1 : w[1]'(by omega) ≠ 1 := fun h => by
          have := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans hwj.symm); omega
        have hw1_ne2 : w[1]'(by omega) ≠ 2 := fun h => by
          have := (List.Nodup.getElem_inj_iff hnodup).mp (h.trans h2.symm); omega
        exact hF0 ⟨by omega, by omega⟩
    omega
  have hw1_eq1 : w[1]'(by omega) = 1 := by
    have ham1_in : w[0]'(by omega) - 1 ∈ w := by
      apply hperm.mem_iff.mpr; rw [List.mem_range']
      have := (hw_mem _ (List.getElem_mem (by omega : 0 < w.length))).2
      exact ⟨w[0]'(by omega) - 2, by omega, by omega⟩
    rw [List.mem_iff_getElem] at ham1_in
    obtain ⟨j, hj, hwj⟩ := ham1_in
    have hjne0 : j ≠ 0 := fun h => by subst h; omega
    have hw1_lt : w[1]'(by omega) < w[0]'(by omega) := by
      by_cases hj1 : j = 1
      · subst hj1; omega
      · have hF0 := hF 0 j (by omega) hj
        simp only [List.getD_eq_getElem _ _ (by omega : 0 < w.length),
          List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega : 1 < w.length)] at hF0
        have hne : w[1]'(by omega) ≠ w[0]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
        by_contra hge; push_neg at hge
        exact hF0 ⟨by omega, by omega⟩
    have h1in : 1 ∈ w := hperm.mem_iff.mpr (by rw [List.mem_range']; exact ⟨0, by omega, by omega⟩)
    rw [List.mem_iff_getElem] at h1in
    obtain ⟨p, hp, hwp⟩ := h1in
    have hpne0 : p ≠ 0 := fun h => by subst h; omega
    by_cases hp1 : p = 1
    · subst hp1; exact hwp
    · exfalso
      have h1_nonLRM : ¬ isLRM w ⟨1, by omega⟩ := by
        intro h; have := h ⟨0, by omega⟩ (show (0 : ℕ) < 1 by omega); simp only [Fin.getElem_fin] at this; omega
      have hp_nonLRM : ¬ isLRM w ⟨p, hp⟩ := by
        intro h; have := h ⟨0, by omega⟩ (show (0 : ℕ) < p by omega); simp only [Fin.getElem_fin] at this; omega
      have hlt := nonLRM_strictMono hperm h321 (show (1 : ℕ) < p by omega)
        h1_nonLRM hp_nonLRM
      simp only [Fin.getElem_fin] at hlt
      have hw1_ge1 := (hw_mem _ (List.getElem_mem (by omega : 1 < w.length))).1
      omega
  exact ⟨hw0_ge3, hw1_eq1⟩

lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2; exact hx2.2 hx1.2

/-! Stage 4b: Fishburn indecomposable class for [3, 1, 5, 2, 4] -/

def mkWord31524 (k : ℕ) (S : Finset ℕ) : List ℕ :=
  let P := insert 0 S
  let a := k - S.card
  List.ofFn (fun i : Fin k =>
    if i.val ∈ P then a + (P.filter (· < i.val)).card
    else 1 + ((Finset.range i.val).filter (· ∉ P)).card)

lemma mkWord31524_length (k : ℕ) (S : Finset ℕ) :
    (mkWord31524 k S).length = k := by
  simp [mkWord31524]

lemma mkWord31524_getElem (k : ℕ) (S : Finset ℕ) (i : ℕ) (hi : i < k) :
    (mkWord31524 k S)[i]'(by rw [mkWord31524_length]; exact hi) =
      if i ∈ insert 0 S then (k - S.card) + ((insert 0 S).filter (· < i)).card
      else 1 + ((Finset.range i).filter (· ∉ insert 0 S)).card := by
  simp [mkWord31524]

lemma finset_filter_lt_strictMono {P : Finset ℕ} {i j : ℕ} (hi : i ∈ P) (hij : i < j) :
    (P.filter (· < i)).card < (P.filter (· < j)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, Finset.mem_filter.mpr ⟨hi, hij⟩, fun h => by simp at h⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 hij⟩

lemma finset_range_filter_not_mem_strictMono {P : Finset ℕ} {i j : ℕ} (hi : i ∉ P) (hij : i < j) :
    ((Finset.range i).filter (· ∉ P)).card < ((Finset.range j).filter (· ∉ P)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij, hi⟩, fun h => by simp at h⟩
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨lt_trans hx.1 hij, hx.2⟩

lemma mkWord31524_mem_indec {k : ℕ} (hk : 3 ≤ k) {S : Finset ℕ}
    (hS : S ⊆ Finset.Ico 2 (k - 1)) :
    mkWord31524 k S ∈ fishburnIndec k [3, 1, 5, 2, 4] := by
  let P := insert 0 S
  let a := k - S.card
  let w := mkWord31524 k S
  have h0S : (0 : ℕ) ∉ S := fun h => by have := Finset.mem_Ico.mp (hS h); omega
  have h1S : (1 : ℕ) ∉ S := fun h => by have := Finset.mem_Ico.mp (hS h); omega
  have hkm1S : k - 1 ∉ S := fun h => by have := Finset.mem_Ico.mp (hS h); omega
  have h0P : (0 : ℕ) ∈ P := Finset.mem_insert_self 0 S
  have h1P : (1 : ℕ) ∉ P := by simp [P, h1S]
  have hkm1P : k - 1 ∉ P := by simp [P, hkm1S]; omega
  have hScard : S.card ≤ k - 3 := by
    calc S.card ≤ (Finset.Ico 2 (k - 1)).card := Finset.card_le_card hS
    _ = k - 3 := by rw [Nat.card_Ico]; omega
  have ha_ge3 : 3 ≤ a := by omega
  have hPcard : P.card = S.card + 1 := Finset.card_insert_of_notMem h0S
  have hPsub : P ⊆ Finset.range k := by
    intro x hx
    rw [Finset.mem_range]
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · omega
    · have := Finset.mem_Ico.mp (hS hxS); omega
  have hcompl_card : ((Finset.range k).filter (· ∉ P)).card = a - 1 := by
    have h1 := card_filter_add_not (Finset.range k) (· ∈ P)
    have h2 : (Finset.range k).filter (· ∈ P) = P := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      intro hx; exact Finset.mem_range.mp (hPsub hx)
    rw [h2, Finset.card_range, hPcard] at h1
    omega
  have hwlen : w.length = k := mkWord31524_length k S
  have hw_P_bounds : ∀ i (hi : i < k), i ∈ P → a ≤ w[i]'(by omega) ∧ w[i]'(by omega) ≤ k := by
    intro i hi hiP
    rw [mkWord31524_getElem k S i hi, if_pos hiP]
    have hlt : ((insert 0 S).filter (· < i)).card < P.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, hiP, fun h => by simp at h⟩
      · exact Finset.filter_subset _ _
    dsimp only [a]; omega
  have hw_nP_bounds : ∀ i (hi : i < k), i ∉ P → 1 ≤ w[i]'(by omega) ∧ w[i]'(by omega) ≤ a - 1 := by
    intro i hi hiP
    rw [mkWord31524_getElem k S i hi, if_neg hiP]
    have hlt : ((Finset.range i).filter (· ∉ insert 0 S)).card < ((Finset.range k).filter (· ∉ P)).card :=
      finset_range_filter_not_mem_strictMono hiP hi
    omega
  have hw0 : w[0]'(by omega) = a := by
    rw [mkWord31524_getElem k S 0 (by omega), if_pos h0P]
    have : P.filter (· < 0) = ∅ := by ext x; simp
    change a + (P.filter (· < 0)).card = a; rw [this]; simp
  have hw1 : w[1]'(by omega) = 1 := by
    rw [mkWord31524_getElem k S 1 (by omega), if_neg h1P]
    have h0' : (Finset.range 1).filter (· ∉ insert 0 S) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hx hnot; have hx0 : x = 0 := by omega
      exact hnot (hx0 ▸ Finset.mem_insert_self 0 S)
    rw [h0']; simp
  have hw_last : w[k - 1]'(by omega) = a - 1 := by
    rw [mkWord31524_getElem k S (k - 1) (by omega), if_neg hkm1P]
    have hsub : (Finset.range k).filter (· ∉ P) = insert (k - 1) ((Finset.range (k - 1)).filter (· ∉ P)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · intro ⟨hx1, hx2⟩
        by_cases hxeq : x = k - 1
        · exact Or.inl hxeq
        · exact Or.inr ⟨by omega, hx2⟩
      · rintro (rfl | ⟨hx1, hx2⟩)
        · exact ⟨by omega, hkm1P⟩
        · exact ⟨by omega, hx2⟩
    have hnotmem : k - 1 ∉ (Finset.range (k - 1)).filter (· ∉ P) := by simp
    rw [hsub, Finset.card_insert_of_notMem hnotmem] at hcompl_card
    dsimp only [P] at hcompl_card; omega
  have hw_P_mono : ∀ i j (hi : i < k) (hj : j < k), i < j → i ∈ P → j ∈ P →
      w[i]'(by omega) < w[j]'(by omega) := by
    intro i j hi hj hij hiP hjP
    rw [mkWord31524_getElem k S i hi, if_pos hiP, mkWord31524_getElem k S j hj, if_pos hjP]
    have := finset_filter_lt_strictMono (P := insert 0 S) hiP hij; omega
  have hw_nP_mono : ∀ i j (hi : i < k) (hj : j < k), i < j → i ∉ P → j ∉ P →
      w[i]'(by omega) < w[j]'(by omega) := by
    intro i j hi hj hij hiP hjP
    rw [mkWord31524_getElem k S i hi, if_neg hiP, mkWord31524_getElem k S j hj, if_neg hjP]
    have := finset_range_filter_not_mem_strictMono (P := insert 0 S) hiP hij; omega
  have hnodup : w.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext
    simp only at heq
    have hi' : i < k := by omega
    have hj' : j < k := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · by_cases hiP : i ∈ P <;> by_cases hjP : j ∈ P
      · have := hw_P_mono i j hi' hj' hij hiP hjP; omega
      · have := (hw_P_bounds i hi' hiP).1; have := (hw_nP_bounds j hj' hjP).2; omega
      · have := (hw_nP_bounds i hi' hiP).2; have := (hw_P_bounds j hj' hjP).1; omega
      · have := hw_nP_mono i j hi' hj' hij hiP hjP; omega
    · by_cases hiP : i ∈ P <;> by_cases hjP : j ∈ P
      · have := hw_P_mono j i hj' hi' hji hjP hiP; omega
      · have := (hw_P_bounds i hi' hiP).1; have := (hw_nP_bounds j hj' hjP).2; omega
      · have := (hw_nP_bounds i hi' hiP).2; have := (hw_P_bounds j hj' hjP).1; omega
      · have := hw_nP_mono j i hj' hi' hji hjP hiP; omega
  have hperm : w.Perm (List.range' 1 k) := by
    rw [List.perm_ext_iff_of_nodup hnodup List.nodup_range']
    have hsub : w.toFinset ⊆ (List.range' 1 k).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      rw [List.mem_iff_getElem] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [List.mem_range']
      by_cases hiP : i ∈ P
      · have := hw_P_bounds i (by omega) hiP; exact ⟨w[i] - 1, by omega, by omega⟩
      · have := hw_nP_bounds i (by omega) hiP; exact ⟨w[i] - 1, by omega, by omega⟩
    have hcard : w.toFinset.card = (List.range' 1 k).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup, List.toFinset_card_of_nodup List.nodup_range',
        hwlen, List.length_range']
    have heq : w.toFinset = (List.range' 1 k).toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp heq x
  have hF : isFishburn w := by
    intro i j hij hj
    rw [hwlen] at hj
    simp only [List.getD_eq_getElem _ _ (by omega : i < w.length),
      List.getD_eq_getElem _ _ (by omega : j < w.length),
      List.getD_eq_getElem _ _ (by omega : i + 1 < w.length)]
    rintro ⟨heq, hlt⟩
    by_cases hiP : i ∈ P <;> by_cases hjP : j ∈ P
    · have := hw_P_mono i j (by omega) hj (by omega) hiP hjP; omega
    · have h1 := (hw_P_bounds i (by omega) hiP).1
      have h2 := (hw_nP_bounds j hj hjP).2
      have hwi_eq : w[i]'(by omega) = a := by omega
      have hi0 : i = 0 := by
        have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[i]'(by omega) = w[0]'(by omega) by rw [hwi_eq, hw0])
        exact this
      subst hi0
      simp only [Nat.zero_add] at hlt
      rw [hw1] at hlt; omega
    · have := (hw_nP_bounds i (by omega) hiP).2; have := (hw_P_bounds j hj hjP).1; omega
    · have := hw_nP_mono i j (by omega) hj (by omega) hiP hjP; omega
  have h321 : ¬ occurs [3, 2, 1] w := by
    rw [occurs_iff_strictMono (by decide : ([3, 2, 1] : List ℕ).Perm (List.range' 1 3))]
    rintro ⟨f, hf, hval⟩
    have h01 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val := hf (by decide)
    have h12 : (f ⟨1, by decide⟩).val < (f ⟨2, by decide⟩).val := hf (by decide)
    have hv10 : w[f ⟨1, by decide⟩] < w[f ⟨0, by decide⟩] := hval (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩) (by decide)
    have hv21 : w[f ⟨2, by decide⟩] < w[f ⟨1, by decide⟩] := hval (i := ⟨2, by decide⟩) (j := ⟨1, by decide⟩) (by decide)
    simp only [Fin.getElem_fin] at hv10 hv21
    by_cases h0 : (f ⟨0, by decide⟩).val ∈ P <;>
    by_cases h1 : (f ⟨1, by decide⟩).val ∈ P <;>
    by_cases h2 : (f ⟨2, by decide⟩).val ∈ P
    · have := hw_P_mono _ _ (by omega) (by omega) h01 h0 h1; omega
    · have := hw_P_mono _ _ (by omega) (by omega) h01 h0 h1; omega
    · have := (hw_nP_bounds _ (by omega) h1).2; have := (hw_P_bounds _ (by omega) h2).1; omega
    · have := hw_nP_mono _ _ (by omega) (by omega) h12 h1 h2; omega
    · have := (hw_nP_bounds _ (by omega) h0).2; have := (hw_P_bounds _ (by omega) h1).1; omega
    · have := (hw_nP_bounds _ (by omega) h0).2; have := (hw_P_bounds _ (by omega) h1).1; omega
    · have := hw_nP_mono _ _ (by omega) (by omega) h01 h0 h1; omega
    · have := hw_nP_mono _ _ (by omega) (by omega) h01 h0 h1; omega
  have hpat : ¬ occurs [3, 1, 5, 2, 4] w := by
    rw [occurs_iff_strictMono (by decide : ([3, 1, 5, 2, 4] : List ℕ).Perm (List.range' 1 5))]
    rintro ⟨f, hf, hval⟩
    have h01 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val := hf (by decide)
    have h24 : (f ⟨2, by decide⟩).val < (f ⟨4, by decide⟩).val := hf (by decide)
    have hv10 : w[f ⟨1, by decide⟩] < w[f ⟨0, by decide⟩] := hval (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩) (by decide)
    have hv04 : w[f ⟨0, by decide⟩] < w[f ⟨4, by decide⟩] := hval (i := ⟨0, by decide⟩) (j := ⟨4, by decide⟩) (by decide)
    have hv42 : w[f ⟨4, by decide⟩] < w[f ⟨2, by decide⟩] := hval (i := ⟨4, by decide⟩) (j := ⟨2, by decide⟩) (by decide)
    simp only [Fin.getElem_fin] at hv10 hv04 hv42
    have h4nP : (f ⟨4, by decide⟩).val ∉ P := by
      intro h4P
      by_cases h2P : (f ⟨2, by decide⟩).val ∈ P
      · have := hw_P_mono _ _ (by omega) (by omega) h24 h2P h4P; omega
      · have := (hw_nP_bounds _ (by omega) h2P).2; have := (hw_P_bounds _ (by omega) h4P).1; omega
    have h4lt : w[(f ⟨4, by decide⟩).val]'(by omega) ≤ a - 1 := (hw_nP_bounds _ (by omega) h4nP).2
    have h0nP : (f ⟨0, by decide⟩).val ∉ P := by
      intro h0P; have := (hw_P_bounds _ (by omega) h0P).1; omega
    have h1nP : (f ⟨1, by decide⟩).val ∉ P := by
      intro h1P; have := (hw_P_bounds _ (by omega) h1P).1; omega
    have := hw_nP_mono _ _ (by omega) (by omega) h01 h0nP h1nP
    omega
  have hindec : isSumIndecomp w := by
    intro r hr1 hr2
    rw [hwlen] at hr2
    by_cases hra : r < a
    · exact ⟨⟨0, by omega⟩, by simp only; omega, by simp only [Fin.getElem_fin]; rw [hw0]; omega⟩
    · by_contra hall
      push_neg at hall
      have hsub_take : (w.take r).toFinset ⊆ (Finset.Icc 1 r).erase (a - 1) := by
        intro x hx
        rw [List.mem_toFinset, List.mem_iff_getElem] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        have hik : i < w.length := lt_of_lt_of_le hi (by rw [List.length_take]; exact min_le_right _ _)
        rw [List.length_take, hwlen, min_eq_left (by omega)] at hi
        simp only [List.getElem_take]
        have hle := hall ⟨i, hik⟩ hi
        simp only [Fin.getElem_fin] at hle
        rw [Finset.mem_erase, Finset.mem_Icc]
        refine ⟨?_, ?_, hle⟩
        · intro heq
          have hlast_eq : w[i]'hik = w[k - 1]'(by omega) := by rw [heq, hw_last]
          have := (List.Nodup.getElem_inj_iff hnodup).mp hlast_eq
          omega
        · have := hperm.subset (List.getElem_mem hik)
          rw [List.mem_range'] at this; omega
      have hcard_le := Finset.card_le_card hsub_take
      have hnodup_take : (w.take r).Nodup := hnodup.sublist (List.take_sublist r w)
      rw [List.toFinset_card_of_nodup hnodup_take, List.length_take, hwlen, min_eq_left (by omega)] at hcard_le
      have ham1_mem : a - 1 ∈ Finset.Icc 1 r := by rw [Finset.mem_Icc]; omega
      rw [Finset.card_erase_of_mem ham1_mem, Nat.card_Icc] at hcard_le
      omega
  refine ⟨⟨hperm, hF, h321, hpat⟩, ?_, hindec⟩
  intro h; have := congrArg List.length h; simp [mkWord31524_length] at this; omega

lemma mkWord31524_injOn {k : ℕ} (hk : 3 ≤ k) :
    Set.InjOn (mkWord31524 k) ((Finset.Ico 2 (k - 1)).powerset : Set (Finset ℕ)) := by
  intro S1 hS1 S2 hS2 heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS1 hS2
  have hchar : ∀ S (hS : S ⊆ Finset.Ico 2 (k - 1)) i,
      i ∈ S ↔ 2 ≤ i ∧ i < k - 1 ∧
        (mkWord31524 k S).getD 0 0 < (mkWord31524 k S).getD i 0 := by
    intro S hS i
    have h0S : (0 : ℕ) ∉ S := fun h => by have := Finset.mem_Ico.mp (hS h); omega
    have hScard : S.card ≤ k - 3 := by
      calc S.card ≤ (Finset.Ico 2 (k - 1)).card := Finset.card_le_card hS
      _ = k - 3 := by rw [Nat.card_Ico]; omega
    have hw0 : (mkWord31524 k S).getD 0 0 = k - S.card := by
      rw [List.getD_eq_getElem _ _ (by rw [mkWord31524_length]; omega),
        mkWord31524_getElem k S 0 (by omega), if_pos (Finset.mem_insert_self 0 S)]
      have : (insert 0 S).filter (· < 0) = ∅ := by ext x; simp
      rw [this]; simp
    constructor
    · intro hiS
      have hico := Finset.mem_Ico.mp (hS hiS)
      refine ⟨hico.1, hico.2, ?_⟩
      rw [hw0, List.getD_eq_getElem _ _ (by rw [mkWord31524_length]; omega),
        mkWord31524_getElem k S i (by omega), if_pos (Finset.mem_insert_of_mem hiS)]
      have h0mem : 0 ∈ (insert 0 S).filter (· < i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 S, by omega⟩
      have hpos : 0 < ((insert 0 S).filter (· < i)).card := Finset.card_pos.mpr ⟨0, h0mem⟩
      omega
    · rintro ⟨hi2, hik, hlt⟩
      rw [hw0, List.getD_eq_getElem _ _ (by rw [mkWord31524_length]; omega), mkWord31524_getElem k S i (by omega)] at hlt
      by_contra hiS
      have hiP : i ∉ insert 0 S := by simp [hiS]; omega
      rw [if_neg hiP] at hlt
      have hPsub : insert 0 S ⊆ Finset.range k := by
        intro x hx; rw [Finset.mem_range]
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · omega
        · have := Finset.mem_Ico.mp (hS hxS); omega
      have hcompl : ((Finset.range k).filter (· ∉ insert 0 S)).card = k - S.card - 1 := by
        have h1 := card_filter_add_not (Finset.range k) (· ∈ insert 0 S)
        have h2 : (Finset.range k).filter (· ∈ insert 0 S) = insert 0 S := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
          intro hx; exact Finset.mem_range.mp (hPsub hx)
        rw [h2, Finset.card_range, Finset.card_insert_of_notMem h0S] at h1
        omega
      have hlt2 := finset_range_filter_not_mem_strictMono hiP (show i < k by omega)
      omega
  ext i
  rw [hchar S1 hS1 i, hchar S2 hS2 i]
  simp only [heq]

lemma fishburnIndec_31524_surj {k : ℕ} (hk : 3 ≤ k) {w : List ℕ}
    (hw : w ∈ fishburnIndec k [3, 1, 5, 2, 4]) :
    ∃ S ∈ (Finset.Ico 2 (k - 1)).powerset, mkWord31524 k S = w := by
  obtain ⟨⟨hperm, hF, h321, hpat⟩, hw_ne, hindec⟩ := hw
  have hwlen : w.length = k := by rw [hperm.length_eq, List.length_range']
  have hnodup : w.Nodup := hperm.nodup_iff.mpr List.nodup_range'
  have hw_mem : ∀ x ∈ w, 1 ≤ x ∧ x ≤ k := fun x hx => by
    have := hperm.subset hx; rw [List.mem_range'] at this; omega
  obtain ⟨hw0_ge3, hw1_eq1⟩ := fishburn_indec_head_ge3_and_snd_eq1 hk hperm hF h321 hindec
  let a := w[0]'(by omega)
  let P : Finset ℕ := (Finset.range k).filter (fun i =>
    ∀ j < i, w.getD j 0 < w.getD i 0)
  have hP_iff : ∀ i (hi : i < k), i ∈ P ↔ isLRM w ⟨i, by omega⟩ := by
    intro i hi
    simp only [P, Finset.mem_filter, Finset.mem_range, isLRM, true_and, hi]
    constructor
    · intro h j hj
      have := h j.val hj
      simp only [List.getD_eq_getElem _ _ (by omega : j.val < w.length),
        List.getD_eq_getElem _ _ (by omega : i < w.length)] at this
      exact this
    · intro h j hj
      have := h ⟨j, by omega⟩ hj
      simp only [List.getD_eq_getElem _ _ (by omega : j < w.length),
        List.getD_eq_getElem _ _ (by omega : i < w.length)]
      exact this
  have h0P : 0 ∈ P := by rw [hP_iff 0 (by omega)]; intro j hj; dsimp only at hj; omega
  have h1P : 1 ∉ P := by
    rw [hP_iff 1 (by omega)]; intro h
    have := h ⟨0, by omega⟩ (show (0 : ℕ) < 1 by omega); simp only [Fin.getElem_fin] at this; omega
  have hkm1P : k - 1 ∉ P := by
    rw [hP_iff (k - 1) (by omega)]; intro h
    have hmax : w[k - 1]'(by omega) = k := by
      have hkin : k ∈ w := hperm.mem_iff.mpr (by rw [List.mem_range']; exact ⟨k - 1, by omega, by omega⟩)
      rw [List.mem_iff_getElem] at hkin
      obtain ⟨j, hj, hwj⟩ := hkin
      by_cases hjeq : j = k - 1
      · subst hjeq; exact hwj
      · have := h ⟨j, hj⟩ (show (⟨j, hj⟩ : Fin w.length).val < (⟨k - 1, by omega⟩ : Fin w.length).val by simp only; omega); simp only [Fin.getElem_fin] at this
        have := (hw_mem _ (List.getElem_mem (by omega : k - 1 < w.length))).2; omega
    obtain ⟨i, hi1, hi2⟩ := hindec (k - 1) (by omega) (by omega)
    have hne : w[i] ≠ w[k - 1]'(by omega) := fun heq => by
      have := (List.Nodup.getElem_inj_iff hnodup).mp heq; omega
    have hle := (hw_mem _ (List.getElem_mem i.isLt)).2
    simp only [Fin.getElem_fin] at hi2 hne; omega
  have hnonLRM_lt_a : ∀ i (hi : i < k), i ∉ P → w[i]'(by omega) < a := by
    intro i hi hiP
    by_contra hge; push_neg at hge
    have hne : w[i]'(by omega) ≠ a := fun h => by
      have := (List.Nodup.getElem_inj_iff hnodup).mp h; subst this; exact hiP h0P
    have hgt : a < w[i]'(by omega) := lt_of_le_of_ne hge hne.symm
    -- Find position q of a - 1
    have ham1_in : a - 1 ∈ w := hperm.mem_iff.mpr (by
      rw [List.mem_range']; have := (hw_mem _ (List.getElem_mem (by omega : 0 < w.length))).2
      exact ⟨a - 2, by omega, by omega⟩)
    rw [List.mem_iff_getElem] at ham1_in
    obtain ⟨q, hq, hwq⟩ := ham1_in
    have hq_gt1 : 1 < q := by
      by_contra hle; push_neg at hle
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> omega
    have hq_nP : q ∉ P := by
      rw [hP_iff q (by omega)]; intro h
      have := h ⟨0, by omega⟩ (by simp; omega); simp only [Fin.getElem_fin] at this; omega
    have hq_lt_i : q < i := by
      by_contra hge; push_neg at hge
      have hne_qi : q ≠ i := fun h => by subst h; omega
      have hiq : i < q := lt_of_le_of_ne hge (Ne.symm hne_qi)
      have hlt := nonLRM_strictMono hperm h321 (i := ⟨i, by omega⟩) (j := ⟨q, hq⟩) hiq
        ((hP_iff i hi).not.mp hiP) ((hP_iff q (by omega)).not.mp hq_nP)
      simp only [Fin.getElem_fin] at hlt; omega
    -- Find p < i with w[p] > w[i] (since i is not LRM)
    have hi_nLRM := (hP_iff i hi).not.mp hiP
    unfold isLRM at hi_nLRM; push_neg at hi_nLRM
    obtain ⟨p, hpi, hwp⟩ := hi_nLRM
    have hwp_gt : w[i]'(by omega) < w[p] := lt_of_le_of_ne hwp (fun h => by
      have := (List.Nodup.getElem_inj_iff hnodup).mp h; dsimp only at hpi; omega)
    -- Take the FIRST position p0 < i with w[p0] > a
    have hex_gt_a : ∃ t, t < k ∧ a < w.getD t 0 := ⟨p.val, by omega, by
      rw [List.getD_eq_getElem _ _ p.isLt]; simp only [Fin.getElem_fin] at hwp_gt; omega⟩
    let p0 := Nat.find hex_gt_a
    have hp0_spec := Nat.find_spec hex_gt_a
    have hp0_lt : p0 < k := hp0_spec.1
    have hwp0_gt : a < w[p0]'(by omega) := by
      have := hp0_spec.2; rwa [List.getD_eq_getElem _ _ (by omega : p0 < w.length)] at this
    have hp0_gt1 : 1 < p0 := by
      by_contra hle; push_neg at hle
      rcases (show p0 = 0 ∨ p0 = 1 by omega) with h0 | h1
      · simp only [h0] at hwp0_gt; omega
      · simp only [h1] at hwp0_gt; omega
    -- Show p0 < q (otherwise w.take a has all elements <= a)
    have hp0_lt_q : p0 < q := by
      by_contra hge; push_neg at hge
      have hne_pq : p0 ≠ q := fun h => by subst h; omega
      have hqp0 : q < p0 := lt_of_le_of_ne hge hne_pq.symm
      -- Every position < p0 has value <= a
      have hbefore_le : ∀ t (ht : t < p0), w[t]'(by omega) ≤ a := by
        intro t ht
        have hmin := Nat.find_min hex_gt_a ht
        push_neg at hmin
        have := hmin (by omega)
        rwa [List.getD_eq_getElem _ _ (by omega : t < w.length)] at this
      -- Also every value in 1..a appears before p0, so p0 >= a
      have hall_le_a_before : ∀ x, 1 ≤ x → x ≤ a → ∃ t, ∃ (_ : t < p0), w[t]'(by omega) = x := by
        intro x hx1 hxa
        have hxin : x ∈ w := hperm.mem_iff.mpr (by
          rw [List.mem_range']; have := (hw_mem _ (List.getElem_mem (by omega : 0 < w.length))).2
          exact ⟨x - 1, by omega, by omega⟩)
        rw [List.mem_iff_getElem] at hxin
        obtain ⟨t, ht, hwt⟩ := hxin
        by_cases htx : x = a
        · exact ⟨0, by omega, by omega⟩
        · by_cases htxm1 : x = a - 1
          · exact ⟨q, hqp0, by omega⟩
          · refine ⟨t, ?_, hwt⟩
            have ht_nP : t ∉ P := by
              rw [hP_iff t (by omega)]; intro h
              have htne0 : t ≠ 0 := fun h0 => by subst h0; omega
              have := h ⟨0, by omega⟩ (by simp; omega); simp only [Fin.getElem_fin] at this; omega
            by_contra ht_ge; push_neg at ht_ge
            have hqt : q < t := by omega
            have hlt := nonLRM_strictMono hperm h321 (i := ⟨q, hq⟩) (j := ⟨t, ht⟩) hqt
              ((hP_iff q (by omega)).not.mp hq_nP) ((hP_iff t (by omega)).not.mp ht_nP)
            simp only [Fin.getElem_fin] at hlt; omega
      -- Count: at least a distinct positions < p0, so a <= p0
      have ha_le_p0 : a ≤ p0 := by
        have hsub : Finset.Icc 1 a ⊆ (w.take p0).toFinset := by
          intro x hx
          rw [Finset.mem_Icc] at hx
          obtain ⟨t, ht, hwt⟩ := hall_le_a_before x hx.1 hx.2
          rw [List.mem_toFinset, List.mem_iff_getElem]
          exact ⟨t, by rw [List.length_take]; omega, by simp [List.getElem_take, hwt]⟩
        have hcard := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hcard
        have hcard2 : (w.take p0).toFinset.card ≤ p0 := by
          calc (w.take p0).toFinset.card ≤ (w.take p0).length := List.toFinset_card_le _
          _ ≤ p0 := List.length_take_le p0 w
        omega
      -- Now w.take a has all elements <= a, contradicting hindec!
      have ha_lt_k : a < k := by
        have := (hw_mem _ (List.getElem_mem (by omega : p0 < w.length))).2; omega
      obtain ⟨idx, hidx1, hidx2⟩ := hindec a (by omega) (by omega)
      have := hbefore_le idx.val (by omega)
      simp only [Fin.getElem_fin] at hidx2; omega
    -- Wait: we need p with p < q and w[p] > w[i] OR p0 < q with w[p0] > w[i]!
    -- Check if w[p] > w[i] and p < q: if p < q, (0, 1, p, q, i) is 31524!
    -- What if q < p < i? Then w[p] > w[i] > a, and w[p0] > a with p0 < q:
    -- if w[p0] > w[i], (0, 1, p0, q, i) is 31524!
    -- if w[p0] < w[i], wait: p0 < q < i, w[0]=a < w[p0] < w[i], can we still get 31524?
    -- YES: take the LARGEST w[t] with t < q? No, even simpler:
    -- If p < q: (0, 1, p, q, i) has values (a, 1, w[p], a-1, w[i]) -> 1 < a-1 < a < w[i] < w[p] -> 31524!
    -- If q < p: since w[p0] > a and w[p0] < w[i] < w[p], what about p0?
    -- Wait: i is a non-LRM, and if q < p < i, then why can't w = [3, 1, 4, 2, 6, 5]?
    -- CHECK [3, 1, 4, 2, 6, 5]: 3,1,4,2 is DECOMPOSABLE!
    -- Wait: what if w = [3, 1, 5, 2, 6, 4]? Here p0=2 (val 5), q=3 (val 2), p=4 (val 6), i=5 (val 4)!
    -- Look at (0, 1, p0=2, q=3, i=5) in [3, 1, 5, 2, 6, 4]: values (3, 1, 5, 2, 4) -> 31524!!
    -- Why did w[p0] > w[i] happen there? Because i is the FIRST non-LRM > a?
    -- YES!! Take i to be the MINIMUM non-LRM > a! No, take j = FIRST position with j ∉ P and w[j] > a!
    -- No, take the MINIMUM value among {w[j] | j ∉ P, w[j] > a} (which IS the first non-LRM > a since non-LRMs are increasing)!
    -- For THAT i: can w[p0] < w[i]?
    -- If w[p0] < w[i]: what about ALL values in {a+1, ..., w[p0]-1}? They are < w[p0] < w[i], so NONE of them can be a non-LRM (by minimality of i)!
    -- Wait: p0 is the FIRST LRM > a, so every element BEFORE p0 is <= a!
    -- So ALL values in {a+1, ..., w[p0]-1} MUST appear AFTER p0, hence they are NON-LRMs (since w[p0] is to their left and > them)!
    -- So if a + 1 < w[p0], then w[p0] - 1 is a non-LRM > a and < w[p0], so by minimality of w[i], w[i] <= w[p0] - 1 < w[p0]!!
    -- And if w[p0] = a + 1: then w[p0] = a + 1, and what about q (pos of a - 1)?
    -- Wait: if w[p0] = a + 1 and p0 < q, then all elements before q are <= a + 1?
    -- Wait: what if there is another LRM p1 between p0 and q?
    -- Look at the MAXIMUM value M = max { w[t] | t < q }!
    -- If M > w[i]: let t0 < q attain M; then (0, 1, t0, q, i) is 31524!!
    -- If M < w[i]: then EVERY element at t <= q has w[t] <= M < w[i]!
    -- And EVERY value in {1, ..., M} MUST appear at or before q!
    -- Why? For x <= a: we already know 1..a-1 appear <= q (non-LRMs are increasing and w[q]=a-1) and a is at 0 < q.
    -- For a < x <= M: if x appeared AFTER q, then x would be a non-LRM (since t0 < q has w[t0] = M >= x, and x != M since M is at t0 < q, so x < M)!
    -- Then x is a non-LRM > a with x < M < w[i], contradicting MINIMALITY of w[i]!!
    -- Therefore EVERY value in {1, ..., M} appears at position <= q, so w.take M has only values <= M (with M < w[i] <= k), CONTRADICTING INDECOMPOSABILITY!!
    -- OH!! THAT ARGUMENT IS SO CLEAN!!
    exfalso
    -- Let j0 be the minimum position j < k with j ∉ P ∧ a < w[j]
    have hex_j : ∃ j, j < k ∧ j ∉ P ∧ a < w.getD j 0 :=
      ⟨i, hi, hiP, by rwa [List.getD_eq_getElem _ _ (by omega : i < w.length)]⟩
    let j0 := Nat.find hex_j
    have hj0_spec := Nat.find_spec hex_j
    have hj0_lt : j0 < k := hj0_spec.1
    have hj0_nP : j0 ∉ P := hj0_spec.2.1
    have hwj0_gt : a < w[j0]'(by omega) := by
      have := hj0_spec.2.2; rwa [List.getD_eq_getElem _ _ (by omega : j0 < w.length)] at this
    have hj0_min : ∀ t (ht : t < k), t ∉ P → a < w[t]'(by omega) → w[j0]'(by omega) ≤ w[t]'(by omega) := by
      intro t ht htP hwt
      by_cases hle : j0 ≤ t
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (nonLRM_strictMono hperm h321 (i := ⟨j0, by omega⟩) (j := ⟨t, by omega⟩) hlt
            ((hP_iff j0 hj0_lt).not.mp hj0_nP) ((hP_iff t ht).not.mp htP))
      · exfalso
        have hnot := Nat.find_min hex_j (show t < j0 by omega)
        exact hnot ⟨ht, htP, by rwa [List.getD_eq_getElem _ _ (by omega : t < w.length)]⟩
    have hq_lt_j0 : q < j0 := by
      by_contra hge; push_neg at hge
      have hne_qj : q ≠ j0 := fun h => by subst h; omega
      have hj0q : j0 < q := lt_of_le_of_ne hge (Ne.symm hne_qj)
      have hlt := nonLRM_strictMono hperm h321 (i := ⟨j0, by omega⟩) (j := ⟨q, hq⟩) hj0q
        ((hP_iff j0 hj0_lt).not.mp hj0_nP) ((hP_iff q (by omega)).not.mp hq_nP)
      simp only [Fin.getElem_fin] at hlt; omega
    -- Check if there exists t < q with w[j0] < w[t]
    by_cases hex_big : ∃ t, ∃ (_ : t < q), w[j0]'(by omega) < w[t]'(by omega)
    · obtain ⟨t, htq, hwt⟩ := hex_big
      have ht_gt1 : 1 < t := by
        by_contra hle; push_neg at hle
        rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> omega
      apply hpat
      rw [occurs_iff_strictMono (by decide : ([3, 1, 5, 2, 4] : List ℕ).Perm (List.range' 1 5))]
      refine ⟨fun idx => match idx.val with
        | 0 => ⟨0, by omega⟩
        | 1 => ⟨1, by omega⟩
        | 2 => ⟨t, by omega⟩
        | 3 => ⟨q, hq⟩
        | _ => ⟨j0, by omega⟩, ?_, ?_⟩
      · intro u v huv; fin_cases u <;> fin_cases v <;> simp only [Fin.lt_def] at huv ⊢ <;> omega
      · intro u v huv; fin_cases u <;> fin_cases v <;>
          simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at huv ⊢ <;> omega
    · push_neg at hex_big
      -- Take M = max of w[t] for t < q (note p0 < q has w[p0] > a, so M > a)
      let S_q : Finset ℕ := (Finset.range q).image (fun t => w.getD t 0)
      have hSq_ne : S_q.Nonempty := ⟨w.getD 0 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
      let M := S_q.max' hSq_ne
      have hM_mem : M ∈ S_q := Finset.max'_mem S_q hSq_ne
      obtain ⟨t0, ht0_range, ht0_eq⟩ := Finset.mem_image.mp hM_mem
      have ht0_lt_q : t0 < q := Finset.mem_range.mp ht0_range
      have hM_eq : M = w[t0]'(by omega) := by
        rw [← ht0_eq, List.getD_eq_getElem _ _ (by omega : t0 < w.length)]
      have hM_le : ∀ t (ht : t < q), w[t]'(by omega) ≤ M := fun t ht => by
        have hmem : w[t]'(by omega) ∈ S_q := Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht,
          List.getD_eq_getElem _ _ (by omega : t < w.length)⟩
        exact Finset.le_max' S_q _ hmem
      have hM_gt_a : a < M := lt_of_lt_of_le hwp0_gt (hM_le p0 hp0_lt_q)
      have hM_lt_j0 : M < w[j0]'(by omega) := by
        have hle := hex_big t0 ht0_lt_q
        have hne : w[t0]'(by omega) ≠ w[j0]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
        omega
      -- Show every x in 1..M appears at some position <= q
      have hall_le_M : ∀ x, 1 ≤ x → x ≤ M → ∃ t, ∃ (_ : t ≤ q), w[t]'(by omega) = x := by
        intro x hx1 hxM
        have hxin : x ∈ w := hperm.mem_iff.mpr (by
          rw [List.mem_range']; have := (hw_mem _ (List.getElem_mem (by omega : j0 < w.length))).2
          exact ⟨x - 1, by omega, by omega⟩)
        rw [List.mem_iff_getElem] at hxin
        obtain ⟨t, ht, hwt⟩ := hxin
        by_contra hnot
        push_neg at hnot
        have hqt : q < t := by
          by_contra hle; push_neg at hle
          exact hnot t hle hwt
        have ht_nP : t ∉ P := by
          rw [hP_iff t (by omega)]; intro h
          have := h ⟨t0, by omega⟩ (by simp; omega); simp only [Fin.getElem_fin] at this; omega
        by_cases hxa : x ≤ a
        · have hxa_lt : x < a := by
            by_contra heq; have hxeq : x = a := by omega
            have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[t]'ht = w[0]'(by omega) by rw [hwt, hxeq])
            omega
          have hlt := nonLRM_strictMono hperm h321 (i := ⟨q, hq⟩) (j := ⟨t, ht⟩) hqt
            ((hP_iff q (by omega)).not.mp hq_nP) ((hP_iff t (by omega)).not.mp ht_nP)
          simp only [Fin.getElem_fin] at hlt; omega
        · have hmin := hj0_min t (by omega) ht_nP (by omega)
          omega
      -- So M <= q + 1, and in fact every element at position <= q is <= M (since w[q] = a - 1 < M)!
      have hM_le_q1 : M ≤ q + 1 := by
        have hsub : Finset.Icc 1 M ⊆ (w.take (q + 1)).toFinset := by
          intro x hx
          rw [Finset.mem_Icc] at hx
          obtain ⟨t, ht, hwt⟩ := hall_le_M x hx.1 hx.2
          rw [List.mem_toFinset, List.mem_iff_getElem]
          exact ⟨t, by rw [List.length_take]; omega, by simp [List.getElem_take, hwt]⟩
        have hcard := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hcard
        have hcard2 : (w.take (q + 1)).toFinset.card ≤ q + 1 := by
          calc (w.take (q + 1)).toFinset.card ≤ (w.take (q + 1)).length := List.toFinset_card_le _
          _ ≤ q + 1 := List.length_take_le (q + 1) w
        omega
      have hM_lt_k : M < k := by
        have := (hw_mem _ (List.getElem_mem (by omega : j0 < w.length))).2; omega
      obtain ⟨idx, hidx1, hidx2⟩ := hindec M (by omega) (by omega)
      simp only [Fin.getElem_fin] at hidx2
      by_cases hidx_q : idx.val < q
      · have := hM_le idx.val hidx_q; omega
      · have : idx.val = q := by omega
        have hweq : w[idx.val]'idx.isLt = w[q]'hq := by congr 1
        omega
  -- Now every non-LRM is < a, and every LRM >= a!
  have hLRM_ge_a : ∀ i (hi : i < k), i ∈ P → a ≤ w[i]'(by omega) := by
    intro i hi hiP
    by_cases hi0 : i = 0
    · subst hi0; exact le_refl _
    · have := ((hP_iff i hi).mp hiP) ⟨0, by omega⟩ (show (⟨0, by omega⟩ : Fin w.length).val < (⟨i, by omega⟩ : Fin w.length).val by simp only; omega)
      simp only [Fin.getElem_fin] at this; omega
  -- Define S = P.erase 0
  let S := P.erase 0
  have hSsub : S ⊆ Finset.Ico 2 (k - 1) := by
    intro x hx
    rw [Finset.mem_erase] at hx
    have hxlt : x < k := Finset.mem_range.mp (Finset.mem_filter.mp hx.2).1
    rw [Finset.mem_Ico]
    refine ⟨?_, ?_⟩
    · by_contra hlt; push_neg at hlt
      interval_cases x
      · exact hx.1 rfl
      · exact h1P hx.2
    · by_contra hge; push_neg at hge
      have : x = k - 1 := by omega
      subst this; exact hkm1P hx.2
  have hPins : insert 0 S = P := Finset.insert_erase h0P
  -- Show a = k - S.card
  have ha_eq : a = k - S.card := by
    -- Number of non-LRMs is a - 1 (bijection with 1..a-1)
    have hbij : ((Finset.range k).filter (· ∉ P)).card = a - 1 := by
      have himg : ((Finset.range k).filter (· ∉ P)).image (fun i => w.getD i 0) = Finset.Icc 1 (a - 1) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨i, ⟨hi, hiP⟩, rfl⟩
          rw [List.getD_eq_getElem _ _ (by omega : i < w.length)]
          exact ⟨(hw_mem _ (List.getElem_mem (by omega : i < w.length))).1,
            by have := hnonLRM_lt_a i hi hiP; omega⟩
        · intro ⟨hx1, hxa⟩
          have hxin : x ∈ w := hperm.mem_iff.mpr (by
            rw [List.mem_range']; have := (hw_mem _ (List.getElem_mem (by omega : 0 < w.length))).2
            exact ⟨x - 1, by omega, by omega⟩)
          rw [List.mem_iff_getElem] at hxin
          obtain ⟨i, hi, hwi⟩ := hxin
          refine ⟨i, ⟨by omega, ?_⟩, by rw [List.getD_eq_getElem _ _ hi, hwi]⟩
          intro hiP; have := hLRM_ge_a i (by omega) hiP; omega
      have hinj : Set.InjOn (fun i => w.getD i 0) ((Finset.range k).filter (· ∉ P) : Set ℕ) := by
        intro i hi j hj heq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
        simp only [List.getD_eq_getElem _ _ (by omega : i < w.length),
          List.getD_eq_getElem _ _ (by omega : j < w.length)] at heq
        exact (List.Nodup.getElem_inj_iff hnodup).mp heq
      have hcard := Finset.card_image_of_injOn hinj
      rw [himg, Nat.card_Icc] at hcard
      omega
    have h1 := card_filter_add_not (Finset.range k) (· ∈ P)
    have h2 : (Finset.range k).filter (· ∈ P) = P := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      intro hx; exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    rw [h2, Finset.card_range, hbij, ← hPins, Finset.card_insert_of_notMem (Finset.notMem_erase 0 P)] at h1
    have hSc : S.card = (P.erase 0).card := rfl
    have ha3 : 3 ≤ a := hw0_ge3
    omega
  refine ⟨S, Finset.mem_powerset.mpr hSsub, ?_⟩
  apply List.ext_getElem
  · rw [mkWord31524_length, hwlen]
  · intro i hi1 hi2
    have hik : i < k := by rw [mkWord31524_length] at hi1; exact hi1
    rw [mkWord31524_getElem k S i hik, hPins, ← ha_eq]
    by_cases hiP : i ∈ P
    · rw [if_pos hiP]
      -- w[i] = a + (P.filter (· < i)).card because LRM values are strictly increasing on P and equal Icc a k
      have himg : (P.filter (· < i)).image (fun j => w.getD j 0) = Finset.Ico a (w[i]'hi2) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨j, ⟨hjP, hji⟩, rfl⟩
          have hjk : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hjP).1
          rw [List.getD_eq_getElem _ _ (by omega : j < w.length)]
          exact ⟨hLRM_ge_a j hjk hjP, ((hP_iff i hik).mp hiP) ⟨j, by omega⟩ hji⟩
        · intro ⟨hxa, hxi⟩
          have hxin : x ∈ w := hperm.mem_iff.mpr (by
            rw [List.mem_range']; have := (hw_mem _ (List.getElem_mem hi2)).2
            exact ⟨x - 1, by omega, by omega⟩)
          rw [List.mem_iff_getElem] at hxin
          obtain ⟨j, hj, hwj⟩ := hxin
          have hjP : j ∈ P := by
            by_contra hjnP; have := hnonLRM_lt_a j (by omega) hjnP; omega
          have hji : j < i := by
            by_contra hge; push_neg at hge
            have hne : j ≠ i := fun h => by subst h; omega
            have hij : i < j := lt_of_le_of_ne hge (Ne.symm hne)
            have := ((hP_iff j (by omega)).mp hjP) ⟨i, hi2⟩ hij
            simp only [Fin.getElem_fin] at this; omega
          exact ⟨j, ⟨hjP, hji⟩, by rw [List.getD_eq_getElem _ _ hj, hwj]⟩
      have hinj : Set.InjOn (fun j => w.getD j 0) (P.filter (· < i) : Set ℕ) := by
        intro j1 hj1 j2 hj2 heq
        rw [Finset.mem_coe, Finset.mem_filter] at hj1 hj2
        have hj1k : j1 < k := Finset.mem_range.mp (Finset.mem_filter.mp hj1.1).1
        have hj2k : j2 < k := Finset.mem_range.mp (Finset.mem_filter.mp hj2.1).1
        simp only [List.getD_eq_getElem _ _ (by omega : j1 < w.length),
          List.getD_eq_getElem _ _ (by omega : j2 < w.length)] at heq
        exact (List.Nodup.getElem_inj_iff hnodup).mp heq
      have hcard := Finset.card_image_of_injOn hinj
      rw [himg, Nat.card_Ico] at hcard
      have := hLRM_ge_a i hik hiP
      omega
    · rw [if_neg hiP]
      have himg : ((Finset.range i).filter (· ∉ P)).image (fun j => w.getD j 0) = Finset.Ico 1 (w[i]'hi2) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨j, ⟨hji, hjnP⟩, rfl⟩
          rw [List.getD_eq_getElem _ _ (by omega : j < w.length)]
          have hlt := nonLRM_strictMono hperm h321 (i := ⟨j, by omega⟩) (j := ⟨i, hi2⟩) hji
            ((hP_iff j (by omega)).not.mp hjnP) ((hP_iff i hik).not.mp hiP)
          simp only [Fin.getElem_fin] at hlt
          exact ⟨(hw_mem _ (List.getElem_mem (by omega : j < w.length))).1, hlt⟩
        · intro ⟨hx1, hxi⟩
          have hxin : x ∈ w := hperm.mem_iff.mpr (by
            rw [List.mem_range']; have := (hw_mem _ (List.getElem_mem hi2)).2
            exact ⟨x - 1, by omega, by omega⟩)
          rw [List.mem_iff_getElem] at hxin
          obtain ⟨j, hj, hwj⟩ := hxin
          have hjnP : j ∉ P := by
            intro hjP; have := hLRM_ge_a j (by omega) hjP; have := hnonLRM_lt_a i hik hiP; omega
          have hji : j < i := by
            by_contra hge; push_neg at hge
            have hne : j ≠ i := fun h => by subst h; omega
            have hij : i < j := lt_of_le_of_ne hge (Ne.symm hne)
            have hlt := nonLRM_strictMono hperm h321 (i := ⟨i, hi2⟩) (j := ⟨j, hj⟩) hij
              ((hP_iff i hik).not.mp hiP) ((hP_iff j (by omega)).not.mp hjnP)
            simp only [Fin.getElem_fin] at hlt; omega
          exact ⟨j, ⟨hji, hjnP⟩, by rw [List.getD_eq_getElem _ _ hj, hwj]⟩
      have hinj : Set.InjOn (fun j => w.getD j 0) ((Finset.range i).filter (· ∉ P) : Set ℕ) := by
        intro j1 hj1 j2 hj2 heq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj1 hj2
        simp only [List.getD_eq_getElem _ _ (by omega : j1 < w.length),
          List.getD_eq_getElem _ _ (by omega : j2 < w.length)] at heq
        exact (List.Nodup.getElem_inj_iff hnodup).mp heq
      have hcard := Finset.card_image_of_injOn hinj
      rw [himg, Nat.card_Ico] at hcard
      have := (hw_mem _ (List.getElem_mem hi2)).1
      omega

lemma fishburnIndec_31524_card (k : ℕ) (hk : 1 ≤ k) :
    (fishburnIndec k [3, 1, 5, 2, 4]).ncard = indecCount k := by
  by_cases hk3 : k < 3
  · interval_cases k
    · exact fishburn_indec_small_1 [3, 1, 5, 2, 4] (by decide)
    · exact fishburn_indec_small_2 [3, 1, 5, 2, 4] (by decide)
  · push_neg at hk3
    have heq : fishburnIndec k [3, 1, 5, 2, 4] =
        mkWord31524 k '' ((Finset.Ico 2 (k - 1)).powerset : Set (Finset ℕ)) := by
      ext w; simp only [Set.mem_image, Finset.mem_coe]
      constructor
      · intro hw; exact fishburnIndec_31524_surj hk3 hw
      · rintro ⟨S, hS, rfl⟩
        exact mkWord31524_mem_indec hk3 (Finset.mem_powerset.mp hS)
    rw [heq, (Set.ncard_image_iff (Finset.finite_toSet _)).mpr (mkWord31524_injOn hk3),
      Set.ncard_coe_finset, Finset.card_powerset, Nat.card_Ico]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    simp [indecCount]

lemma fishburnAvoiders_31524 (n : ℕ) :
    (fishburnAvoiders n [3, 1, 5, 2, 4]).ncard = pellSeq n := by
  apply fishburnAvoiders_eq_pellSeq_of_indec [3, 1, 5, 2, 4] (m := 5) (by decide) (by omega)
  · intro r hr1 hr2; simp only [List.length_cons, List.length_nil] at hr2
    interval_cases r
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨2, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨2, by decide⟩, by decide, by decide⟩
  · exact fishburnIndec_31524_card

/-! Stage 4c: Fishburn indecomposable class for [4, 1, 5, 2, 3] -/

def isFishburnGe2 (word : List ℕ) : Prop :=
  ∀ i j, i + 1 < j → j < word.length → 2 ≤ word.getD j 0 →
    ¬ (word.getD i 0 = word.getD j 0 + 1 ∧ word.getD j 0 + 1 < word.getD (i + 1) 0)

def fishburnGe2Indec (k : ℕ) : Set (List ℕ) :=
  {w | w.Perm (List.range' 1 k) ∧ isFishburnGe2 w ∧
    ¬ occurs [3, 2, 1] w ∧ ¬ occurs [4, 1, 5, 2, 3] w ∧ w ≠ [] ∧ isSumIndecomp w}

lemma fishburnGe2Indec_finite (k : ℕ) : (fishburnGe2Indec k).Finite := by
  let f : List ℕ → (Fin k → Fin (k + 1)) := fun w i =>
    if h : w.getD i.val 0 < k + 1 then ⟨w.getD i.val 0, h⟩ else ⟨0, Nat.zero_lt_succ k⟩
  apply Set.Finite.of_finite_image (f := f) (Set.toFinite _)
  intro w1 hw1 w2 hw2 heq
  have hl1 : w1.length = k := by rw [hw1.1.length_eq, List.length_range']
  have hl2 : w2.length = k := by rw [hw2.1.length_eq, List.length_range']
  apply List.ext_getElem (hl1.trans hl2.symm)
  intro i hi1 hi2
  have h1m : w1[i] < k + 1 := by
    have := hw1.1.subset (List.getElem_mem hi1); rw [List.mem_range'] at this; omega
  have h2m : w2[i] < k + 1 := by
    have := hw2.1.subset (List.getElem_mem hi2); rw [List.mem_range'] at this; omega
  have hfi := congrFun heq ⟨i, by omega⟩
  simp only [f, List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2,
    dif_pos h1m, dif_pos h2m, Fin.mk.injEq] at hfi
  exact hfi

def topWord (k : ℕ) : List ℕ :=
  k :: List.range' 1 (k - 1)

def liftVal41523 (a x : ℕ) : ℕ :=
  if x = 1 then a - 1 else x + a - 1

def lift41523 (a : ℕ) (v : List ℕ) : List ℕ :=
  a :: List.range' 1 (a - 2) ++ v.map (liftVal41523 a)

lemma liftVal41523_strictMono {a : ℕ} (ha : 2 ≤ a) {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) :
    liftVal41523 a x < liftVal41523 a y := by
  unfold liftVal41523
  split_ifs <;> omega

lemma liftVal41523_injOn {a : ℕ} (ha : 2 ≤ a) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (heq : liftVal41523 a x = liftVal41523 a y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := liftVal41523_strictMono ha hx h; omega
  · have := liftVal41523_strictMono ha hy h; omega

lemma topWord_length {k : ℕ} (hk : 1 ≤ k) : (topWord k).length = k := by
  simp [topWord]; omega

lemma topWord_getElem {k : ℕ} (hk : 1 ≤ k) (i : ℕ) (hi : i < k) :
    (topWord k)[i]'(by rw [topWord_length hk]; exact hi) = if i = 0 then k else i := by
  cases i with
  | zero => simp [topWord]
  | succ i =>
    simp [topWord]
    omega

lemma topWord_mem_fishburnGe2Indec {k : ℕ} (hk : 2 ≤ k) :
    topWord k ∈ fishburnGe2Indec k := by
  have hlen : (topWord k).length = k := topWord_length (by omega)
  have hperm : (topWord k).Perm (List.range' 1 k) := by
    have h1 : List.range' 1 k = List.range' 1 (k - 1) ++ [k] := by
      have h := List.range'_append (s := 1) (m := k - 1) (n := 1) (step := 1)
      simp only [one_mul, show 1 + (k - 1) = k by omega, show k - 1 + 1 = k by omega] at h
      simpa using h.symm
    rw [h1, topWord]
    exact List.perm_append_singleton k (List.range' 1 (k - 1)) |>.symm
  have hF : isFishburnGe2 (topWord k) := by
    intro i j hij hj _
    rw [hlen] at hj
    simp only [List.getD_eq_getElem _ _ (by omega : i < (topWord k).length),
      List.getD_eq_getElem _ _ (by omega : j < (topWord k).length),
      List.getD_eq_getElem _ _ (by omega : i + 1 < (topWord k).length)]
    rw [topWord_getElem (by omega) i (by omega), topWord_getElem (by omega) j hj,
      topWord_getElem (by omega) (i + 1) (by omega)]
    split_ifs <;> omega
  have h321 : ¬ occurs [3, 2, 1] (topWord k) := by
    rw [occurs_iff_strictMono (by decide : ([3, 2, 1] : List ℕ).Perm (List.range' 1 3))]
    rintro ⟨f, hf, hval⟩
    have h12 : (f ⟨1, by decide⟩).val < (f ⟨2, by decide⟩).val := hf (by decide)
    have hv21 : (topWord k)[f ⟨2, by decide⟩] < (topWord k)[f ⟨1, by decide⟩] :=
      hval (i := ⟨2, by decide⟩) (j := ⟨1, by decide⟩) (by decide)
    have h01 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val := hf (by decide)
    simp only [Fin.getElem_fin] at hv21
    rw [topWord_getElem (by omega) _ (by omega), topWord_getElem (by omega) _ (by omega)] at hv21
    split_ifs at hv21 <;> omega
  have h41523 : ¬ occurs [4, 1, 5, 2, 3] (topWord k) := by
    rw [occurs_iff_strictMono (by decide : ([4, 1, 5, 2, 3] : List ℕ).Perm (List.range' 1 5))]
    rintro ⟨f, hf, hval⟩
    have h02 : (f ⟨0, by decide⟩).val < (f ⟨2, by decide⟩).val := hf (by decide)
    have h23 : (f ⟨2, by decide⟩).val < (f ⟨3, by decide⟩).val := hf (by decide)
    have hv32 : (topWord k)[f ⟨3, by decide⟩] < (topWord k)[f ⟨2, by decide⟩] :=
      hval (i := ⟨3, by decide⟩) (j := ⟨2, by decide⟩) (by decide)
    simp only [Fin.getElem_fin] at hv32
    rw [topWord_getElem (by omega) _ (by omega), topWord_getElem (by omega) _ (by omega)] at hv32
    split_ifs at hv32 <;> omega
  have hindec : isSumIndecomp (topWord k) := by
    intro r hr1 hr2
    rw [hlen] at hr2
    refine ⟨⟨0, by omega⟩, by simp only; omega, ?_⟩
    simp only [Fin.getElem_fin]
    rw [topWord_getElem (by omega) 0 (by omega)]; simp only [ite_true]; omega
  refine ⟨hperm, hF, h321, h41523, by simp [topWord], hindec⟩

lemma lift41523_length {a : ℕ} (ha : 2 ≤ a) (v : List ℕ) :
    (lift41523 a v).length = (a - 1) + v.length := by
  simp [lift41523]; omega

lemma lift41523_getElem_prefix {a : ℕ} (ha : 2 ≤ a) (v : List ℕ) (i : ℕ) (hi : i < a - 1) :
    (lift41523 a v)[i]'(by rw [lift41523_length ha]; omega) = if i = 0 then a else i := by
  unfold lift41523
  rw [List.getElem_append_left (by simp; omega)]
  cases i with
  | zero => simp
  | succ i => simp; omega

lemma lift41523_getElem_suffix {a : ℕ} (ha : 2 ≤ a) (v : List ℕ) (i : ℕ)
    (hi1 : a - 1 ≤ i) (hi2 : i < (a - 1) + v.length) :
    (lift41523 a v)[i]'(by rw [lift41523_length ha]; exact hi2) =
      liftVal41523 a (v[i - (a - 1)]'(by omega)) := by
  unfold lift41523
  have hplen : (a :: List.range' 1 (a - 2)).length = a - 1 := by simp; omega
  rw [List.getElem_append_right (by omega)]
  simp only [hplen, List.getElem_map]

lemma lift41523_mem_fishburnGe2Indec {k a : ℕ} (ha : 2 ≤ a) (hak : a < k)
    {v : List ℕ} (hv : v ∈ fishburnGe2Indec (k - a + 1)) :
    lift41523 a v ∈ fishburnGe2Indec k := by
  obtain ⟨hv_perm, hv_F, hv_321, hv_41523, hv_ne, hv_indec⟩ := hv
  have hvlen : v.length = k - a + 1 := by rw [hv_perm.length_eq, List.length_range']
  have hv_mem : ∀ x ∈ v, 1 ≤ x ∧ x ≤ k - a + 1 := fun x hx => by
    have := hv_perm.subset hx; rw [List.mem_range'] at this; omega
  have hwlen : (lift41523 a v).length = k := by rw [lift41523_length ha, hvlen]; omega
  -- 1. Permutation of 1..k
  have hperm : (lift41523 a v).Perm (List.range' 1 k) := by
    have hmap : (List.range' 1 (k - a + 1)).map (liftVal41523 a) =
        (a - 1) :: List.range' (a + 1) (k - a) := by
      have hsplit : List.range' 1 (k - a + 1) = 1 :: List.range' 2 (k - a) := by
        rw [List.range'_succ]
      rw [hsplit, List.map_cons]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range', liftVal41523]
        rw [if_neg (by omega)]; omega
    have h1 : (lift41523 a v).Perm (a :: List.range' 1 (a - 2) ++ (a - 1) :: List.range' (a + 1) (k - a)) := by
      unfold lift41523
      exact List.Perm.append_left _ ((hv_perm.map _).trans (by rw [hmap]))
    have h2 : (a :: List.range' 1 (a - 2) ++ (a - 1) :: List.range' (a + 1) (k - a)).Perm (List.range' 1 k) := by
      have h_cat1 : List.range' 1 (a - 2) ++ [a - 1] = List.range' 1 (a - 1) := by
        have h := List.range'_append (s := 1) (m := a - 2) (n := 1) (step := 1)
        simp only [one_mul, show 1 + (a - 2) = a - 1 by omega, show a - 2 + 1 = a - 1 by omega] at h
        simpa using h
      have h_cat2 : List.range' 1 (a - 1) ++ a :: List.range' (a + 1) (k - a) = List.range' 1 k := by
        have h := List.range'_append (s := 1) (m := a - 1) (n := k - a + 1) (step := 1)
        simp only [one_mul, show 1 + (a - 1) = a by omega, show a - 1 + (k - a + 1) = k by omega] at h
        rw [List.range'_succ] at h
        exact h
      have h_p1 : (a :: List.range' 1 (a - 2) ++ (a - 1) :: List.range' (a + 1) (k - a)).Perm
          (List.range' 1 (a - 2) ++ [a - 1] ++ (a :: List.range' (a + 1) (k - a))) := by
        simp only [List.cons_append, List.append_assoc, List.singleton_append]
        have hp_mid : (a :: (List.range' 1 (a - 2) ++ (a - 1) :: List.range' (a + 1) (k - a))).Perm
            (List.range' 1 (a - 2) ++ a :: (a - 1) :: List.range' (a + 1) (k - a)) :=
          List.perm_middle.symm
        exact hp_mid.trans (List.Perm.append_left _ (List.Perm.swap (a - 1) a _))
      rw [h_cat1, h_cat2] at h_p1
      exact h_p1
    exact h1.trans h2
  -- 2. isFishburnGe2
  have hF : isFishburnGe2 (lift41523 a v) := by
    intro i j hij hj hj2
    rw [hwlen] at hj
    simp only [List.getD_eq_getElem _ _ (by omega : i < (lift41523 a v).length),
      List.getD_eq_getElem _ _ (by omega : j < (lift41523 a v).length),
      List.getD_eq_getElem _ _ (by omega : i + 1 < (lift41523 a v).length)] at hj2 ⊢
    rintro ⟨heq, hlt⟩
    by_cases hi_pre : i < a - 1
    · rw [lift41523_getElem_prefix ha v i hi_pre] at heq
      by_cases hi0 : i = 0
      · subst hi0; simp only [ite_true] at heq
        by_cases ha2 : a = 2
        · omega
        · rw [lift41523_getElem_prefix ha v 1 (by omega)] at hlt
          simp only [show (1 : ℕ) ≠ 0 by omega, ite_false] at hlt; omega
      · simp only [hi0, ite_false] at heq
        by_cases hj_pre : j < a - 1
        · rw [lift41523_getElem_prefix ha v j hj_pre] at heq
          simp only [show j ≠ 0 by omega, ite_false] at heq; omega
        · rw [lift41523_getElem_suffix ha v j (by omega) (by omega)] at heq
          have hvj := hv_mem _ (List.getElem_mem (by omega : j - (a - 1) < v.length))
          unfold liftVal41523 at heq; split_ifs at heq <;> omega
    · push_neg at hi_pre
      rw [lift41523_getElem_suffix ha v i hi_pre (by omega),
        lift41523_getElem_suffix ha v j (by omega) (by omega)] at heq
      rw [lift41523_getElem_suffix ha v j (by omega) (by omega),
        lift41523_getElem_suffix ha v (i + 1) (by omega) (by omega)] at hlt
      have hvi := hv_mem _ (List.getElem_mem (by omega : i - (a - 1) < v.length))
      have hvj := hv_mem _ (List.getElem_mem (by omega : j - (a - 1) < v.length))
      have hvi1 := hv_mem _ (List.getElem_mem (by omega : i + 1 - (a - 1) < v.length))
      unfold liftVal41523 at heq hlt
      have hvj_ge2 : 2 ≤ v[j - (a - 1)]'(by omega) := by
        by_contra hlt2; push_neg at hlt2
        have hvj1 : v[j - (a - 1)]'(by omega) = 1 := by omega
        simp only [hvj1, ite_true] at heq
        split_ifs at heq <;> omega
      have hvi_ge2 : 2 ≤ v[i - (a - 1)]'(by omega) := by
        by_contra hlt2; push_neg at hlt2
        have hvi1' : v[i - (a - 1)]'(by omega) = 1 := by omega
        simp only [hvi1', ite_true, show v[j - (a - 1)]'(by omega) ≠ 1 by omega, ite_false] at heq
        omega
      have hvi1_ge2 : 2 ≤ v[i + 1 - (a - 1)]'(by omega) := by
        by_contra hlt2; push_neg at hlt2
        have h1' : v[i + 1 - (a - 1)]'(by omega) = 1 := by omega
        simp only [h1', ite_true, show v[j - (a - 1)]'(by omega) ≠ 1 by omega, ite_false] at hlt
        omega
      simp only [show v[i - (a - 1)]'(by omega) ≠ 1 by omega,
        show v[j - (a - 1)]'(by omega) ≠ 1 by omega,
        show v[i + 1 - (a - 1)]'(by omega) ≠ 1 by omega, ite_false] at heq hlt
      have hFv := hv_F (i - (a - 1)) (j - (a - 1)) (by omega) (by omega)
        (by rw [List.getD_eq_getElem _ _ (by omega)]; exact hvj_ge2)
      simp only [List.getD_eq_getElem _ _ (by omega : i - (a - 1) < v.length),
        List.getD_eq_getElem _ _ (by omega : j - (a - 1) < v.length),
        List.getD_eq_getElem _ _ (by omega : i - (a - 1) + 1 < v.length)] at hFv
      have hidx : i + 1 - (a - 1) = i - (a - 1) + 1 := by omega
      have hval_eq : v[i - (a - 1) + 1]'(by omega) = v[i + 1 - (a - 1)]'(by omega) := by congr 1; omega
      apply hFv
      exact ⟨by omega, by rw [hval_eq]; omega⟩
  -- 3. Avoids 321
  have h321 : ¬ occurs [3, 2, 1] (lift41523 a v) := by
    rw [occurs_iff_strictMono (by decide : ([3, 2, 1] : List ℕ).Perm (List.range' 1 3))]
    rintro ⟨f, hf, hval⟩
    have h01 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val := hf (by decide)
    have h12 : (f ⟨1, by decide⟩).val < (f ⟨2, by decide⟩).val := hf (by decide)
    have hv10 : (lift41523 a v)[f ⟨1, by decide⟩] < (lift41523 a v)[f ⟨0, by decide⟩] :=
      hval (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩) (by decide)
    have hv21 : (lift41523 a v)[f ⟨2, by decide⟩] < (lift41523 a v)[f ⟨1, by decide⟩] :=
      hval (i := ⟨2, by decide⟩) (j := ⟨1, by decide⟩) (by decide)
    simp only [Fin.getElem_fin] at hv10 hv21
    -- Show f 0 >= a - 1
    have hf0_ge : a - 1 ≤ (f ⟨0, by decide⟩).val := by
      by_contra hlt; push_neg at hlt
      rw [lift41523_getElem_prefix ha v _ hlt] at hv10
      by_cases h0 : (f ⟨0, by decide⟩).val = 0
      · simp only [h0, ite_true] at hv10
        -- Both f 1 and f 2 have values < a
        by_cases h1_pre : (f ⟨1, by decide⟩).val < a - 1
        · rw [lift41523_getElem_prefix ha v _ h1_pre] at hv21
          simp only [show (f ⟨1, by decide⟩).val ≠ 0 by omega, ite_false] at hv21
          by_cases h2_pre : (f ⟨2, by decide⟩).val < a - 1
          · rw [lift41523_getElem_prefix ha v _ h2_pre] at hv21
            simp only [show (f ⟨2, by decide⟩).val ≠ 0 by omega, ite_false] at hv21; omega
          · rw [lift41523_getElem_suffix ha v _ (by omega) (by omega)] at hv21
            have := hv_mem _ (List.getElem_mem (by omega : (f ⟨2, by decide⟩).val - (a - 1) < v.length))
            unfold liftVal41523 at hv21; split_ifs at hv21 <;> omega
        · rw [lift41523_getElem_suffix ha v _ (by omega) (by omega)] at hv10 hv21
          rw [lift41523_getElem_suffix ha v _ (by omega) (by omega)] at hv21
          have h1m := hv_mem _ (List.getElem_mem (by omega : (f ⟨1, by decide⟩).val - (a - 1) < v.length))
          have h2m := hv_mem _ (List.getElem_mem (by omega : (f ⟨2, by decide⟩).val - (a - 1) < v.length))
          unfold liftVal41523 at hv10 hv21; split_ifs at hv10 hv21 <;> omega
      · simp only [h0, ite_false] at hv10
        by_cases h1_pre : (f ⟨1, by decide⟩).val < a - 1
        · rw [lift41523_getElem_prefix ha v _ h1_pre] at hv10
          simp only [show (f ⟨1, by decide⟩).val ≠ 0 by omega, ite_false] at hv10; omega
        · rw [lift41523_getElem_suffix ha v _ (by omega) (by omega)] at hv10
          have := hv_mem _ (List.getElem_mem (by omega : (f ⟨1, by decide⟩).val - (a - 1) < v.length))
          unfold liftVal41523 at hv10; split_ifs at hv10 <;> omega
    -- Now all three indices are >= a - 1, giving 321 in v!
    apply hv_321
    rw [occurs_iff_strictMono (by decide : ([3, 2, 1] : List ℕ).Perm (List.range' 1 3))]
    refine ⟨fun idx => ⟨(f idx).val - (a - 1), by have := (f idx).isLt; omega⟩, ?_, ?_⟩
    · intro x y hxy; have := hf hxy; simp only [Fin.lt_def] at this ⊢
      have : a - 1 ≤ (f x).val := le_trans hf0_ge (by
        rcases eq_or_lt_of_le (Nat.zero_le x.val) with h0 | hpos
        · have : x = ⟨0, by decide⟩ := Fin.ext h0.symm; rw [this]
        · exact le_of_lt (hf (show (⟨0, by decide⟩ : Fin 3) < x by exact Fin.lt_def.mpr hpos)))
      omega
    · intro x y hxy
      have hv_xy := hval x y hxy
      simp only [Fin.getElem_fin] at hv_xy ⊢
      have hfx : a - 1 ≤ (f x).val := by
        rcases eq_or_lt_of_le (Nat.zero_le x.val) with h0 | hpos
        · have : x = ⟨0, by decide⟩ := Fin.ext h0.symm; rw [this]; exact hf0_ge
        · exact le_trans hf0_ge (le_of_lt (hf (show (⟨0, by decide⟩ : Fin 3) < x by exact Fin.lt_def.mpr hpos)))
      have hfy : a - 1 ≤ (f y).val := by
        rcases eq_or_lt_of_le (Nat.zero_le y.val) with h0 | hpos
        · have : y = ⟨0, by decide⟩ := Fin.ext h0.symm; rw [this]; exact hf0_ge
        · exact le_trans hf0_ge (le_of_lt (hf (show (⟨0, by decide⟩ : Fin 3) < y by exact Fin.lt_def.mpr hpos)))
      rw [lift41523_getElem_suffix ha v _ hfx (by have := (f x).isLt; omega),
        lift41523_getElem_suffix ha v _ hfy (by have := (f y).isLt; omega)] at hv_xy
      by_contra hge; push_neg at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq] at hv_xy; omega
      · have := liftVal41523_strictMono ha
          (hv_mem _ (List.getElem_mem (by have := (f y).isLt; omega))).1 hlt
        omega
  -- 4. Avoids 41523
  have h41523 : ¬ occurs [4, 1, 5, 2, 3] (lift41523 a v) := by
    rw [occurs_iff_strictMono (by decide : ([4, 1, 5, 2, 3] : List ℕ).Perm (List.range' 1 5))]
    rintro ⟨f, hf, hval⟩
    have h01 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val := hf (by decide)
    have h02 : (f ⟨0, by decide⟩).val < (f ⟨2, by decide⟩).val := hf (by decide)
    have h23 : (f ⟨2, by decide⟩).val < (f ⟨3, by decide⟩).val := hf (by decide)
    have h34 : (f ⟨3, by decide⟩).val < (f ⟨4, by decide⟩).val := hf (by decide)
    have hv10 : (lift41523 a v)[f ⟨1, by decide⟩] < (lift41523 a v)[f ⟨0, by decide⟩] :=
      hval (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩) (by decide)
    have hv02 : (lift41523 a v)[f ⟨0, by decide⟩] < (lift41523 a v)[f ⟨2, by decide⟩] :=
      hval (i := ⟨0, by decide⟩) (j := ⟨2, by decide⟩) (by decide)
    have hv34 : (lift41523 a v)[f ⟨3, by decide⟩] < (lift41523 a v)[f ⟨4, by decide⟩] :=
      hval (i := ⟨3, by decide⟩) (j := ⟨4, by decide⟩) (by decide)
    have hv40 : (lift41523 a v)[f ⟨4, by decide⟩] < (lift41523 a v)[f ⟨0, by decide⟩] :=
      hval (i := ⟨4, by decide⟩) (j := ⟨0, by decide⟩) (by decide)
    simp only [Fin.getElem_fin] at hv10 hv02 hv34 hv40
    have hf0_ge : a - 1 ≤ (f ⟨0, by decide⟩).val := by
      by_contra hlt; push_neg at hlt
      rw [lift41523_getElem_prefix ha v _ hlt] at hv10 hv02 hv40
      by_cases h0 : (f ⟨0, by decide⟩).val = 0
      · simp only [h0, ite_true] at hv02 hv40
        have hf2_ge : a - 1 ≤ (f ⟨2, by decide⟩).val := by
          by_contra h2lt; push_neg at h2lt
          rw [lift41523_getElem_prefix ha v _ h2lt] at hv02
          simp only [show (f ⟨2, by decide⟩).val ≠ 0 by omega, ite_false] at hv02; omega
        have hf3l : (f ⟨3, by decide⟩).val < (a - 1) + v.length := by have := (f ⟨3, by decide⟩).isLt; omega
        have hf4l : (f ⟨4, by decide⟩).val < (a - 1) + v.length := by have := (f ⟨4, by decide⟩).isLt; omega
        rw [lift41523_getElem_suffix ha v _ (by omega) hf3l] at hv34
        rw [lift41523_getElem_suffix ha v _ (by omega) hf4l] at hv34 hv40
        have h3m := hv_mem _ (List.getElem_mem (by omega : (f ⟨3, by decide⟩).val - (a - 1) < v.length))
        have h4m := hv_mem _ (List.getElem_mem (by omega : (f ⟨4, by decide⟩).val - (a - 1) < v.length))
        unfold liftVal41523 at hv34 hv40; split_ifs at hv34 hv40 <;> omega
      · simp only [h0, ite_false] at hv10
        by_cases h1_pre : (f ⟨1, by decide⟩).val < a - 1
        · rw [lift41523_getElem_prefix ha v _ h1_pre] at hv10
          simp only [show (f ⟨1, by decide⟩).val ≠ 0 by omega, ite_false] at hv10; omega
        · have hf1l : (f ⟨1, by decide⟩).val < (a - 1) + v.length := by have := (f ⟨1, by decide⟩).isLt; omega
          rw [lift41523_getElem_suffix ha v _ (by omega) hf1l] at hv10
          have := hv_mem _ (List.getElem_mem (by omega : (f ⟨1, by decide⟩).val - (a - 1) < v.length))
          unfold liftVal41523 at hv10; split_ifs at hv10 <;> omega
    apply hv_41523
    rw [occurs_iff_strictMono (by decide : ([4, 1, 5, 2, 3] : List ℕ).Perm (List.range' 1 5))]
    refine ⟨fun idx => ⟨(f idx).val - (a - 1), by have := (f idx).isLt; omega⟩, ?_, ?_⟩
    · intro x y hxy; have := hf hxy; simp only [Fin.lt_def] at this ⊢
      have : a - 1 ≤ (f x).val := le_trans hf0_ge (by
        rcases eq_or_lt_of_le (Nat.zero_le x.val) with h0 | hpos
        · have : x = ⟨0, by decide⟩ := Fin.ext h0.symm; rw [this]
        · exact le_of_lt (hf (show (⟨0, by decide⟩ : Fin 5) < x by exact Fin.lt_def.mpr hpos)))
      omega
    · intro x y hxy
      have hv_xy := hval x y hxy
      simp only [Fin.getElem_fin] at hv_xy ⊢
      have hfx : a - 1 ≤ (f x).val := by
        rcases eq_or_lt_of_le (Nat.zero_le x.val) with h0 | hpos
        · have : x = ⟨0, by decide⟩ := Fin.ext h0.symm; rw [this]; exact hf0_ge
        · exact le_trans hf0_ge (le_of_lt (hf (show (⟨0, by decide⟩ : Fin 5) < x by exact Fin.lt_def.mpr hpos)))
      have hfy : a - 1 ≤ (f y).val := by
        rcases eq_or_lt_of_le (Nat.zero_le y.val) with h0 | hpos
        · have : y = ⟨0, by decide⟩ := Fin.ext h0.symm; rw [this]; exact hf0_ge
        · exact le_trans hf0_ge (le_of_lt (hf (show (⟨0, by decide⟩ : Fin 5) < y by exact Fin.lt_def.mpr hpos)))
      rw [lift41523_getElem_suffix ha v _ hfx (by have := (f x).isLt; omega),
        lift41523_getElem_suffix ha v _ hfy (by have := (f y).isLt; omega)] at hv_xy
      by_contra hge; push_neg at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq] at hv_xy; omega
      · have := liftVal41523_strictMono ha
          (hv_mem _ (List.getElem_mem (by have := (f y).isLt; omega))).1 hlt
        omega
  -- 5. isSumIndecomp
  have hindec : isSumIndecomp (lift41523 a v) := by
    intro r hr1 hr2
    rw [hwlen] at hr2
    by_cases hra : r < a
    · refine ⟨⟨0, by omega⟩, by simp only; omega, ?_⟩
      simp only [Fin.getElem_fin, lift41523_getElem_prefix ha v 0 (by omega), ite_true]; omega
    · push_neg at hra
      obtain ⟨j, hj1, hj2⟩ := hv_indec (r - (a - 1)) (by omega) (by omega)
      refine ⟨⟨j.val + (a - 1), by omega⟩, by simp only; omega, ?_⟩
      simp only [Fin.getElem_fin] at hj2 ⊢
      rw [lift41523_getElem_suffix ha v (j.val + (a - 1)) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      unfold liftVal41523
      split_ifs <;> omega
  exact ⟨hperm, hF, h321, h41523, by simp [lift41523], hindec⟩

lemma lift41523_injOn {k a : ℕ} (ha : 2 ≤ a) (hak : a < k) :
    Set.InjOn (lift41523 a) (fishburnGe2Indec (k - a + 1)) := by
  intro v1 hv1 v2 hv2 heq
  have hv1_mem : ∀ x ∈ v1, 1 ≤ x := fun x hx => by
    have := hv1.1.subset hx; rw [List.mem_range'] at this; omega
  have hv2_mem : ∀ x ∈ v2, 1 ≤ x := fun x hx => by
    have := hv2.1.subset hx; rw [List.mem_range'] at this; omega
  unfold lift41523 at heq
  have hmap := List.append_cancel_left heq
  apply List.ext_getElem
  · have := congrArg List.length hmap; simpa using this
  · intro i hi1 hi2
    have hgi : (v1.map (liftVal41523 a))[i]'(by simp; exact hi1) =
        (v2.map (liftVal41523 a))[i]'(by simp; exact hi2) := by congr 1
    simp only [List.getElem_map] at hgi
    exact liftVal41523_injOn ha (hv1_mem _ (List.getElem_mem hi1)) (hv2_mem _ (List.getElem_mem hi2)) hgi

lemma fishburnGe2Indec_head_ge3_snd_eq1 {w : List ℕ} {k : ℕ} (hk : 3 ≤ k)
    (hw : w ∈ fishburnGe2Indec k)
    (hw0_ge3 : 3 ≤ w[0]'(by rw [hw.1.length_eq, List.length_range']; omega)) :
    w[1]'(by rw [hw.1.length_eq, List.length_range']; omega) = 1 := by
  obtain ⟨hperm, hF, h321, _, _, _⟩ := hw
  have hwlen : w.length = k := by rw [hperm.length_eq, List.length_range']
  have hnodup : w.Nodup := hperm.nodup_iff.mpr List.nodup_range'
  have hw_mem : ∀ x ∈ w, 1 ≤ x ∧ x ≤ k := fun x hx => by
    have := hperm.subset hx; rw [List.mem_range'] at this; omega
  have ham1_in : w[0]'(by omega) - 1 ∈ w := by
    apply hperm.mem_iff.mpr; rw [List.mem_range']
    have := (hw_mem _ (List.getElem_mem (by omega : 0 < w.length))).2
    exact ⟨w[0]'(by omega) - 2, by omega, by omega⟩
  rw [List.mem_iff_getElem] at ham1_in
  obtain ⟨j, hj, hwj⟩ := ham1_in
  have hjne0 : j ≠ 0 := fun h => by subst h; omega
  have hw1_lt : w[1]'(by omega) < w[0]'(by omega) := by
    by_cases hj1 : j = 1
    · subst hj1; omega
    · have hF0 := hF 0 j (by omega) hj (by rw [List.getD_eq_getElem _ _ hj]; omega)
      simp only [List.getD_eq_getElem _ _ (by omega : 0 < w.length),
        List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega : 1 < w.length)] at hF0
      have hne : w[1]'(by omega) ≠ w[0]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
      by_contra hge; push_neg at hge
      exact hF0 ⟨by omega, by omega⟩
  have h1in : 1 ∈ w := hperm.mem_iff.mpr (by rw [List.mem_range']; exact ⟨0, by omega, by omega⟩)
  rw [List.mem_iff_getElem] at h1in
  obtain ⟨p, hp, hwp⟩ := h1in
  have hpne0 : p ≠ 0 := fun h => by subst h; omega
  by_cases hp1 : p = 1
  · subst hp1; exact hwp
  · exfalso
    have h1_nonLRM : ¬ isLRM w ⟨1, by omega⟩ := by
      intro h; have := h ⟨0, by omega⟩ (show (0 : ℕ) < 1 by omega); simp only [Fin.getElem_fin] at this; omega
    have hp_nonLRM : ¬ isLRM w ⟨p, hp⟩ := by
      intro h; have := h ⟨0, by omega⟩ (show (0 : ℕ) < p by omega); simp only [Fin.getElem_fin] at this; omega
    have hlt := nonLRM_strictMono hperm h321 (i := ⟨1, by omega⟩) (j := ⟨p, hp⟩) (by simp only; omega)
      h1_nonLRM hp_nonLRM
    simp only [Fin.getElem_fin] at hlt
    have hw1_ge1 := (hw_mem _ (List.getElem_mem (by omega : 1 < w.length))).1
    omega

lemma fishburnGe2Indec_decomp {k : ℕ} (hk : 2 ≤ k) {w : List ℕ} (hw : w ∈ fishburnGe2Indec k) :
    w = topWord k ∨ ∃ a ∈ Finset.Ico 2 k, ∃ v ∈ fishburnGe2Indec (k - a + 1), lift41523 a v = w := by
  obtain ⟨hperm, hF, h321, h41523, hw_ne, hindec⟩ := hw
  have hwlen : w.length = k := by rw [hperm.length_eq, List.length_range']
  have hnodup : w.Nodup := hperm.nodup_iff.mpr List.nodup_range'
  have hw_mem : ∀ x ∈ w, 1 ≤ x ∧ x ≤ k := fun x hx => by
    have := hperm.subset hx; rw [List.mem_range'] at this; omega
  let a := w[0]'(by omega)
  have ha_ge2 : 2 ≤ a := by
    by_contra hlt; push_neg at hlt
    have ha1 : a = 1 := by have := (hw_mem _ (List.getElem_mem (by omega : 0 < w.length))).1; omega
    obtain ⟨i, hi1, hi2⟩ := hindec 1 (by omega) (by omega)
    have hi0 : i.val = 0 := by omega
    have : w[i] = w[0]'(by omega) := by simp only [Fin.getElem_fin, hi0]
    omega
  have ha_le : a ≤ k := (hw_mem _ (List.getElem_mem (by omega : 0 < w.length))).2
  by_cases hak : a = k
  · left
    apply List.ext_getElem
    · rw [hwlen, topWord_length (by omega)]
    · intro i hi1 hi2
      rw [topWord_getElem (by omega) i (by omega)]
      by_cases hi0 : i = 0
      · subst hi0; simp only [ite_true]; exact hak
      · simp only [hi0, ite_false]
        -- All positions 1..k-1 are non-LRMs (since w[0] = k), hence strictly increasing 1..k-1!
        have hnLRM : ∀ t (ht : t < k), 0 < t → ¬ isLRM w ⟨t, by omega⟩ := by
          intro t ht ht0 h
          have := h ⟨0, by omega⟩ (show (⟨0, by omega⟩ : Fin w.length).val < (⟨t, by omega⟩ : Fin w.length).val by simp only; omega)
          simp only [Fin.getElem_fin] at this
          have := (hw_mem _ (List.getElem_mem (by omega : t < w.length))).2; omega
        -- So w[t] = t for all 1 <= t < k by counting non-LRMs < t
        have hstrict : ∀ s t (hs : s < k) (ht : t < k), 0 < s → s < t → w[s]'(by omega) < w[t]'(by omega) :=
          fun s t hs ht hs0 hst => nonLRM_strictMono hperm h321 (i := ⟨s, by omega⟩) (j := ⟨t, by omega⟩)
            (by simp only; exact hst) (hnLRM s hs hs0) (hnLRM t ht (by omega))
        -- By induction: t <= w[t] and w[t] <= t
        have hle1 : ∀ t (ht : t < k), 1 ≤ t → t ≤ w[t]'(by omega) := by
          intro t
          induction t with
          | zero => intro _ h; omega
          | succ t ih =>
            intro ht ht1
            cases t with
            | zero => exact (hw_mem _ (List.getElem_mem (by omega : 1 < w.length))).1
            | succ t =>
              have h1 := ih (by omega) (by omega)
              have h2 := hstrict (t + 1) (t + 1 + 1) (by omega) ht (by omega) (by omega)
              omega
        have hle2 : ∀ d, ∀ t (ht : t < k), 1 ≤ t → k - 1 - t = d → w[t]'(by omega) ≤ t := by
          intro d
          induction d with
          | zero =>
            intro t ht ht1 hd
            have htk : t = k - 1 := by omega
            have hne : w[t]'(by omega) ≠ k := fun h => by
              have hw0k : w[0]'(by omega) = k := hak
              have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[t]'(by omega) = w[0]'(by omega) by rw [h, hw0k])
              omega
            have := (hw_mem _ (List.getElem_mem (by omega : t < w.length))).2; omega
          | succ d ih =>
            intro t ht ht1 hd
            have h1 := ih (t + 1) (by omega) (by omega) (by omega)
            have h2 := hstrict t (t + 1) ht (by omega) (by omega) (by omega)
            omega
        have h1 := hle1 i (by omega) (by omega)
        have h2 := hle2 (k - 1 - i) i (by omega) (by omega) rfl
        omega
  · right
    have ha_lt_k : a < k := lt_of_le_of_ne ha_le hak
    have hk3 : 3 ≤ k := by omega
    -- Show w.take (a - 1) = a :: List.range' 1 (a - 2)
    have hpre : ∀ i (hi : i < a - 1), w[i]'(by omega) = if i = 0 then a else i := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; rfl
      · simp only [hi0, ite_false]
        -- Here a >= 3!
        have ha3 : 3 ≤ a := by omega
        have hw1 : w[1]'(by omega) = 1 :=
          fishburnGe2Indec_head_ge3_snd_eq1 hk3 ⟨hperm, hF, h321, h41523, hw_ne, hindec⟩ ha3
        -- Let p0 be the first position with w[p0] > a
        have hex_gt_a : ∃ t, t < k ∧ a < w.getD t 0 := by
          have hkin : k ∈ w := hperm.mem_iff.mpr (by rw [List.mem_range']; exact ⟨k - 1, by omega, by omega⟩)
          rw [List.mem_iff_getElem] at hkin
          obtain ⟨t, ht, hwt⟩ := hkin
          exact ⟨t, by omega, by rw [List.getD_eq_getElem _ _ ht, hwt]; exact ha_lt_k⟩
        let p0 := Nat.find hex_gt_a
        have hp0_spec := Nat.find_spec hex_gt_a
        have hp0_lt : p0 < k := hp0_spec.1
        have hwp0_gt : a < w[p0]'(by omega) := by
          have := hp0_spec.2; rwa [List.getD_eq_getElem _ _ (by omega : p0 < w.length)] at this
        have hp0_gt1 : 1 < p0 := by
          by_contra hle; push_neg at hle
          rcases (show p0 = 0 ∨ p0 = 1 by omega) with h0 | h1
          · simp only [h0] at hwp0_gt; omega
          · simp only [h1] at hwp0_gt; omega
        -- Let q be the position of a - 1
        have ham1_in : a - 1 ∈ w := hperm.mem_iff.mpr (by rw [List.mem_range']; exact ⟨a - 2, by omega, by omega⟩)
        rw [List.mem_iff_getElem] at ham1_in
        obtain ⟨q, hq, hwq⟩ := ham1_in
        have hq_pos : 0 < q := by
          by_contra h0; have hq0 : q = 0 := by omega
          have hweq : w[q]'hq = w[0]'(by omega) := by congr 1
          omega
        have hq_nLRM : ¬ isLRM w ⟨q, hq⟩ := by
          intro h; have := h ⟨0, by omega⟩ (show (⟨0, by omega⟩ : Fin w.length).val < (⟨q, hq⟩ : Fin w.length).val by simp only; exact hq_pos)
          simp only [Fin.getElem_fin] at this; omega
        -- Show p0 < q (otherwise w.take a has only values <= a)
        have hp0_lt_q : p0 < q := by
          by_contra hge; push_neg at hge
          have hne : p0 ≠ q := fun h => by subst h; omega
          have hqp0 : q < p0 := lt_of_le_of_ne hge hne.symm
          have hbefore_le : ∀ t (ht : t < p0), w[t]'(by omega) ≤ a := fun t ht => by
            have hmin := Nat.find_min hex_gt_a ht; push_neg at hmin
            have := hmin (by omega); rwa [List.getD_eq_getElem _ _ (by omega : t < w.length)] at this
          have hall_le_a : ∀ x, 1 ≤ x → x ≤ a → ∃ t, ∃ (_ : t < p0), w[t]'(by omega) = x := by
            intro x hx1 hxa
            by_cases hxa' : x = a
            · exact ⟨0, by omega, hxa'.symm⟩
            · by_cases hxm1 : x = a - 1
              · exact ⟨q, hqp0, by omega⟩
              · have hxin : x ∈ w := hperm.mem_iff.mpr (by rw [List.mem_range']; exact ⟨x - 1, by omega, by omega⟩)
                rw [List.mem_iff_getElem] at hxin
                obtain ⟨t, ht, hwt⟩ := hxin
                refine ⟨t, ?_, hwt⟩
                by_contra hge'; push_neg at hge'
                have ht_nLRM : ¬ isLRM w ⟨t, ht⟩ := by
                  intro h; have := h ⟨0, by omega⟩ (show (0 : ℕ) < t by omega)
                  simp only [Fin.getElem_fin] at this; omega
                have hlt := nonLRM_strictMono hperm h321 (i := ⟨q, hq⟩) (j := ⟨t, ht⟩) (by simp only; omega)
                  hq_nLRM ht_nLRM
                simp only [Fin.getElem_fin] at hlt; omega
          have ha_le_p0 : a ≤ p0 := by
            have hsub : Finset.Icc 1 a ⊆ (w.take p0).toFinset := by
              intro x hx; rw [Finset.mem_Icc] at hx
              obtain ⟨t, ht, hwt⟩ := hall_le_a x hx.1 hx.2
              rw [List.mem_toFinset, List.mem_iff_getElem]
              exact ⟨t, by rw [List.length_take]; omega, by simp [List.getElem_take, hwt]⟩
            have hcard := Finset.card_le_card hsub
            rw [Nat.card_Icc] at hcard
            have hcard2 : (w.take p0).toFinset.card ≤ p0 :=
              le_trans (List.toFinset_card_le _) (List.length_take_le p0 w)
            omega
          obtain ⟨idx, hidx1, hidx2⟩ := hindec a (by omega) (by omega)
          have := hbefore_le idx.val (by omega)
          simp only [Fin.getElem_fin] at hidx2; omega
        -- Show every y in 1..a-2 appears BEFORE p0 (else (0, 1, p0, pos y, q) is 41523!)
        have hsmall_before_p0 : ∀ x, 1 ≤ x → x ≤ a - 2 → ∃ t, ∃ (_ : t < p0), w[t]'(by omega) = x := by
          intro x hx1 hxa
          by_cases hx1' : x = 1
          · exact ⟨1, hp0_gt1, by rw [hw1, hx1']⟩
          · have hxin : x ∈ w := hperm.mem_iff.mpr (by rw [List.mem_range']; exact ⟨x - 1, by omega, by omega⟩)
            rw [List.mem_iff_getElem] at hxin
            obtain ⟨t, ht, hwt⟩ := hxin
            refine ⟨t, ?_, hwt⟩
            by_contra hge; push_neg at hge
            have hp0t : p0 < t := lt_of_le_of_ne hge (fun h => by subst h; omega)
            have ht_nLRM : ¬ isLRM w ⟨t, ht⟩ := by
              intro h; have := h ⟨0, by omega⟩ (show (0 : ℕ) < t by omega)
              simp only [Fin.getElem_fin] at this; omega
            have ht_lt_q : t < q := by
              by_contra hge'; push_neg at hge'
              have hqt : q < t := lt_of_le_of_ne hge' (fun h => by subst h; omega)
              have hlt := nonLRM_strictMono hperm h321 (i := ⟨q, hq⟩) (j := ⟨t, ht⟩) (by simp only; exact hqt)
                hq_nLRM ht_nLRM
              simp only [Fin.getElem_fin] at hlt; omega
            apply h41523
            rw [occurs_iff_strictMono (by decide : ([4, 1, 5, 2, 3] : List ℕ).Perm (List.range' 1 5))]
            refine ⟨fun idx => match idx.val with
              | 0 => ⟨0, by omega⟩
              | 1 => ⟨1, by omega⟩
              | 2 => ⟨p0, by omega⟩
              | 3 => ⟨t, ht⟩
              | _ => ⟨q, hq⟩, ?_, ?_⟩
            · intro u v huv; fin_cases u <;> fin_cases v <;> simp only [Fin.lt_def] at huv ⊢ <;> omega
            · intro u v huv; fin_cases u <;> fin_cases v <;>
                simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at huv ⊢ <;> omega
        -- Since every position < p0 has value <= a, and a - 1 is at q > p0,
        -- positions 1..p0-1 have values in 1..a-2 (injectively) AND all 1..a-2 appear there!
        -- Therefore p0 = a - 1!
        have hp0_eq : p0 = a - 1 := by
          have hsub1 : Finset.Icc 1 (a - 2) ⊆ ((w.take p0).drop 1).toFinset := by
            intro x hx; rw [Finset.mem_Icc] at hx
            obtain ⟨t, ht, hwt⟩ := hsmall_before_p0 x hx.1 hx.2
            have ht0 : 1 ≤ t := by
              by_contra h; have ht0' : t = 0 := by omega
              have hweq : w[t]'(by omega) = w[0]'(by omega) := by congr 1
              omega
            rw [List.mem_toFinset, List.mem_iff_getElem]
            refine ⟨t - 1, ?_, ?_⟩
            · rw [List.length_drop, List.length_take]; omega
            · rw [List.getElem_drop, List.getElem_take]; simp only [show 1 + (t - 1) = t by omega]; exact hwt
          have hsub2 : ((w.take p0).drop 1).toFinset ⊆ Finset.Icc 1 (a - 2) := by
            intro x hx
            rw [List.mem_toFinset, List.mem_iff_getElem] at hx
            obtain ⟨t, ht, rfl⟩ := hx
            have ht' : 1 + t < p0 := by
              rw [List.length_drop, List.length_take] at ht; omega
            rw [List.getElem_drop, List.getElem_take]
            rw [Finset.mem_Icc]
            have hmin := Nat.find_min hex_gt_a ht'
            push_neg at hmin
            have hle := hmin (by omega)
            rw [List.getD_eq_getElem _ _ (by omega : 1 + t < w.length)] at hle
            have hne_a : w[1 + t]'(by omega) ≠ a := fun h => by
              have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[1 + t]'(by omega) = w[0]'(by omega) from h); omega
            have hne_am1 : w[1 + t]'(by omega) ≠ a - 1 := fun h => by
              have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[1 + t]'(by omega) = w[q]'hq by rw [h, hwq]); omega
            exact ⟨(hw_mem _ (List.getElem_mem (by omega : 1 + t < w.length))).1, by omega⟩
          have hnodup' : ((w.take p0).drop 1).Nodup :=
            (hnodup.sublist (List.take_sublist p0 w)).sublist (List.drop_sublist 1 _)
          have heq_fs := Finset.Subset.antisymm hsub2 hsub1
          have hcard := congrArg Finset.card heq_fs
          rw [List.toFinset_card_of_nodup hnodup', List.length_drop, List.length_take,
            hwlen, min_eq_left (by omega), Nat.card_Icc] at hcard
          omega
        -- Positions 1..a-2 are non-LRMs with values in 1..a-2, strictly increasing => w[i] = i!
        have hnLRM_pre : ∀ t (ht : t < a - 1), 0 < t → ¬ isLRM w ⟨t, by omega⟩ := by
          intro t ht ht0 h
          have := h ⟨0, by omega⟩ (show (⟨0, by omega⟩ : Fin w.length).val < (⟨t, by omega⟩ : Fin w.length).val by simp only; exact ht0)
          simp only [Fin.getElem_fin] at this
          have hmin := Nat.find_min hex_gt_a (show t < p0 by omega); push_neg at hmin
          have := hmin (by omega); rw [List.getD_eq_getElem _ _ (by omega : t < w.length)] at this; omega
        have hstrict : ∀ s t (hs : s < a - 1) (ht : t < a - 1), 0 < s → s < t →
            w[s]'(by omega) < w[t]'(by omega) := fun s t hs ht hs0 hst =>
          nonLRM_strictMono hperm h321 (i := ⟨s, by omega⟩) (j := ⟨t, by omega⟩)
            (by simp only; exact hst) (hnLRM_pre s hs hs0) (hnLRM_pre t ht (by omega))
        have hle1 : ∀ t (ht : t < a - 1), 1 ≤ t → t ≤ w[t]'(by omega) := by
          intro t; induction t with
          | zero => intro _ h; omega
          | succ t ih =>
            intro ht ht1
            cases t with
            | zero => rw [hw1]
            | succ t =>
              have h1 := ih (by omega) (by omega)
              have h2 := hstrict (t + 1) (t + 1 + 1) (by omega) ht (by omega) (by omega)
              omega
        have hle2 : ∀ d, ∀ t (ht : t < a - 1), 1 ≤ t → a - 2 - t = d → w[t]'(by omega) ≤ t := by
          intro d; induction d with
          | zero =>
            intro t ht ht1 hd
            have hmin := Nat.find_min hex_gt_a (show t < p0 by omega); push_neg at hmin
            have hle := hmin (by omega); rw [List.getD_eq_getElem _ _ (by omega : t < w.length)] at hle
            have hne_a : w[t]'(by omega) ≠ a := fun h => by
              have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[t]'(by omega) = w[0]'(by omega) from h); omega
            have hne_am1 : w[t]'(by omega) ≠ a - 1 := fun h => by
              have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[t]'(by omega) = w[q]'hq by rw [h, hwq]); omega
            omega
          | succ d ih =>
            intro t ht ht1 hd
            have h1 := ih (t + 1) (by omega) (by omega) (by omega)
            have h2 := hstrict t (t + 1) ht (by omega) (by omega) (by omega)
            omega
        have h1 := hle1 i hi (by omega)
        have h2 := hle2 (a - 2 - i) i hi (by omega) rfl
        omega
    -- Now define v = (w.drop (a - 1)).map (fun x => if x = a - 1 then 1 else x - (a - 1))
    let unlift : ℕ → ℕ := fun x => if x = a - 1 then 1 else x - (a - 1)
    let v := (w.drop (a - 1)).map unlift
    have hvlen : v.length = k - a + 1 := by simp [v, List.length_drop, hwlen]; omega
    -- Show every element of w.drop (a - 1) is either a - 1 or >= a + 1
    have hdrop_vals : ∀ j (hj : j < (w.drop (a - 1)).length),
        (w.drop (a - 1))[j]'hj = a - 1 ∨ a + 1 ≤ (w.drop (a - 1))[j]'hj := by
      intro j hj
      rw [List.getElem_drop]
      have hidx : a - 1 + j < w.length := by rw [List.length_drop] at hj; omega
      have hne0 : w[a - 1 + j]'hidx ≠ a := fun h => by
        have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[a - 1 + j]'hidx = w[0]'(by omega) from h); omega
      by_contra hnot; push_neg at hnot
      have hlt_am1 : w[a - 1 + j]'hidx < a - 1 := by omega
      have hge1 := (hw_mem _ (List.getElem_mem hidx)).1
      have hpre_eq := hpre (w[a - 1 + j]'hidx) hlt_am1
      simp only [show w[a - 1 + j]'hidx ≠ 0 by omega, ite_false] at hpre_eq
      have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[a - 1 + j]'hidx = w[w[a - 1 + j]'hidx]'(by omega) from hpre_eq.symm)
      omega
    have hlift_v : lift41523 a v = w := by
      apply List.ext_getElem
      · rw [lift41523_length ha_ge2, hvlen]; omega
      · intro i hi1 hi2
        by_cases hip : i < a - 1
        · rw [lift41523_getElem_prefix ha_ge2 v i hip, hpre i hip]
        · push_neg at hip
          rw [lift41523_getElem_suffix ha_ge2 v i hip (by rw [lift41523_length ha_ge2] at hi1; exact hi1)]
          simp only [v, List.getElem_map, List.getElem_drop, unlift, liftVal41523]
          have hd := hdrop_vals (i - (a - 1)) (by rw [List.length_drop]; omega)
          rw [List.getElem_drop] at hd
          have hidx : a - 1 + (i - (a - 1)) = i := by omega
          simp only [hidx] at hd ⊢
          rcases hd with h1 | h2
          · simp [h1]
          · have hne1 : w[i]'hi2 ≠ a - 1 := by omega
            simp only [hne1, ite_false]
            rw [if_neg (by omega)]; omega
    have hget_w : ∀ t (ht : t < w.length), w[t]'ht = (lift41523 a v)[t]'(by rw [hlift_v]; exact ht) :=
      fun t ht => by simp only [hlift_v]
    -- Now prove v ∈ fishburnGe2Indec (k - a + 1)!
    have hv_mem : v ∈ fishburnGe2Indec (k - a + 1) := by
      have hv_nodup : v.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        ext; simp only at heq
        have h1 : (lift41523 a v)[i + (a - 1)]'(by rw [lift41523_length ha_ge2]; omega) =
            (lift41523 a v)[j + (a - 1)]'(by rw [lift41523_length ha_ge2]; omega) := by
          rw [lift41523_getElem_suffix ha_ge2 v (i + (a - 1)) (by omega) (by omega),
            lift41523_getElem_suffix ha_ge2 v (j + (a - 1)) (by omega) (by omega)]
          simp only [Nat.add_sub_cancel]; rw [heq]
        have h1' : w[i + (a - 1)]'(by rw [hwlen]; omega) = w[j + (a - 1)]'(by rw [hwlen]; omega) := by
          rw [hget_w, hget_w]; exact h1
        have hij_eq : i + (a - 1) = j + (a - 1) := (List.Nodup.getElem_inj_iff hnodup).mp h1'
        exact Nat.add_right_cancel hij_eq
      have hv_perm : v.Perm (List.range' 1 (k - a + 1)) := by
        rw [List.perm_ext_iff_of_nodup hv_nodup List.nodup_range']
        have hsub : v.toFinset ⊆ (List.range' 1 (k - a + 1)).toFinset := by
          intro x hx; rw [List.mem_toFinset, List.mem_iff_getElem] at hx
          obtain ⟨j, hj, rfl⟩ := hx
          rw [List.mem_toFinset, List.mem_range']
          have hj' : j < (w.drop (a - 1)).length := by simpa [v] using hj
          have hd := hdrop_vals j hj'
          have hle := (hw_mem _ (List.getElem_mem (by rw [List.length_drop] at hj'; omega : a - 1 + j < w.length))).2
          simp only [v, List.getElem_map, unlift]
          rw [List.getElem_drop] at hd ⊢
          rcases hd with h1 | h2
          · rw [if_pos h1]; exact ⟨0, by omega, by omega⟩
          · rw [if_neg (by omega)]; exact ⟨w[a - 1 + j]'(by omega) - a, by omega, by omega⟩
        have hcard : v.toFinset.card = (List.range' 1 (k - a + 1)).toFinset.card := by
          rw [List.toFinset_card_of_nodup hv_nodup, List.toFinset_card_of_nodup List.nodup_range',
            hvlen, List.length_range']
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        intro x; simpa only [List.mem_toFinset] using Finset.ext_iff.mp heq x
      have hv_bounds : ∀ x ∈ v, 1 ≤ x := fun x hx => by
        have := hv_perm.subset hx; rw [List.mem_range'] at this; omega
      have hv_F : isFishburnGe2 v := by
        intro i j hij hj hj2
        rw [hvlen] at hj
        simp only [List.getD_eq_getElem _ _ (by omega : i < v.length),
          List.getD_eq_getElem _ _ (by omega : j < v.length),
          List.getD_eq_getElem _ _ (by omega : i + 1 < v.length)] at hj2 ⊢
        rintro ⟨heq, hlt⟩
        have hFw := hF (i + (a - 1)) (j + (a - 1)) (by omega) (by omega) (by
          rw [List.getD_eq_getElem _ _ (by omega), hget_w,
            lift41523_getElem_suffix ha_ge2 v (j + (a - 1)) (by omega) (by omega)]
          simp only [Nat.add_sub_cancel, liftVal41523]
          rw [if_neg (by omega)]; omega)
        simp only [List.getD_eq_getElem _ _ (by omega : i + (a - 1) < w.length),
          List.getD_eq_getElem _ _ (by omega : j + (a - 1) < w.length),
          List.getD_eq_getElem _ _ (by omega : i + (a - 1) + 1 < w.length)] at hFw
        have hidx1 : i + (a - 1) + 1 = (i + 1) + (a - 1) := by omega
        simp only [hidx1] at hFw
        rw [hget_w (i + (a - 1)), hget_w (j + (a - 1)), hget_w ((i + 1) + (a - 1)),
          lift41523_getElem_suffix ha_ge2 v (i + (a - 1)) (by omega) (by omega),
          lift41523_getElem_suffix ha_ge2 v (j + (a - 1)) (by omega) (by omega),
          lift41523_getElem_suffix ha_ge2 v ((i + 1) + (a - 1)) (by omega) (by omega)] at hFw
        simp only [Nat.add_sub_cancel, liftVal41523] at hFw
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hFw
        exact hFw ⟨by omega, by omega⟩
      have hv_av : ∀ pat : List ℕ, ∀ m : ℕ, pat.Perm (List.range' 1 m) → ¬ occurs pat w → ¬ occurs pat v := by
        intro pat m hpat_p hnot hocc
        apply hnot
        rw [occurs_iff_strictMono hpat_p] at hocc ⊢
        obtain ⟨f, hf, hval⟩ := hocc
        refine ⟨fun idx => ⟨(f idx).val + (a - 1), by have := (f idx).isLt; omega⟩, ?_, ?_⟩
        · intro x y hxy; have := hf hxy; simp only [Fin.lt_def] at this ⊢; omega
        · intro x y hxy
          have hxy' := hval x y hxy
          simp only [Fin.getElem_fin] at hxy' ⊢
          rw [hget_w, hget_w, lift41523_getElem_suffix ha_ge2 v _ (by omega) (by have := (f x).isLt; omega),
            lift41523_getElem_suffix ha_ge2 v _ (by omega) (by have := (f y).isLt; omega)]
          simp only [Nat.add_sub_cancel]
          exact liftVal41523_strictMono ha_ge2 (hv_bounds _ (List.getElem_mem (f x).isLt)) hxy'
      have hv_321 := hv_av [3, 2, 1] 3 (by decide) h321
      have hv_41523 := hv_av [4, 1, 5, 2, 3] 5 (by decide) h41523
      have hv_indec : isSumIndecomp v := by
        intro r hr1 hr2
        rw [hvlen] at hr2
        obtain ⟨idx, hidx1, hidx2⟩ := hindec (r + (a - 1)) (by omega) (by omega)
        simp only [Fin.getElem_fin] at hidx2
        have hidx_ge : a - 1 ≤ idx.val := by
          by_contra hlt; push_neg at hlt
          rw [hget_w idx.val, lift41523_getElem_prefix ha_ge2 v idx.val hlt] at hidx2
          split_ifs at hidx2 <;> omega
        refine ⟨⟨idx.val - (a - 1), by omega⟩, by simp only; omega, ?_⟩
        simp only [Fin.getElem_fin]
        rw [hget_w idx.val, lift41523_getElem_suffix ha_ge2 v idx.val hidx_ge (by omega)] at hidx2
        unfold liftVal41523 at hidx2
        split_ifs at hidx2 <;> omega
      exact ⟨hv_perm, hv_F, hv_321, hv_41523, by intro h; have := congrArg List.length h; rw [hvlen] at this; simp at this, hv_indec⟩
    exact ⟨a, Finset.mem_Ico.mpr ⟨ha_ge2, ha_lt_k⟩, v, hv_mem, hlift_v⟩

lemma sum_pow2_Ico (k : ℕ) (hk : 2 ≤ k) :
    1 + ∑ a ∈ Finset.Ico 2 k, 2 ^ (k - a - 1) = 2 ^ (k - 2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k < 2
    · have : k = 1 := by omega
      subst this; simp
    · push_neg at hk2
      have hico : Finset.Ico 2 (k + 1) = insert k (Finset.Ico 2 k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      have hshift : ∑ a ∈ Finset.Ico 2 k, 2 ^ (k + 1 - a - 1) =
          2 * ∑ a ∈ Finset.Ico 2 k, 2 ^ (k - a - 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mem_Ico] at ha
        have : k + 1 - a - 1 = (k - a - 1) + 1 := by omega
        rw [this, pow_succ']
      rw [hshift]
      have hih := ih hk2
      have hpow : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
        have : k + 1 - 2 = (k - 2) + 1 := by omega
        rw [this, pow_succ']
      have hbase : 2 ^ (k + 1 - k - 1) = 1 := by simp
      rw [hpow, hbase]; omega

lemma fishburnGe2Indec_card (k : ℕ) (hk : 2 ≤ k) :
    (fishburnGe2Indec k).ncard = 2 ^ (k - 2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let piece : ℕ → Set (List ℕ) := fun a => lift41523 a '' fishburnGe2Indec (k - a + 1)
    have hunion : fishburnGe2Indec k =
        {topWord k} ∪ ⋃ a ∈ (Finset.Ico 2 k : Set ℕ), piece a := by
      ext w
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_coe, piece, Set.mem_image]
      constructor
      · intro hw
        rcases fishburnGe2Indec_decomp hk hw with rfl | ⟨a, ha, v, hv, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, ha, v, hv, rfl⟩
      · rintro (rfl | ⟨a, ha, v, hv, rfl⟩)
        · exact topWord_mem_fishburnGe2Indec hk
        · rw [Finset.mem_Ico] at ha
          exact lift41523_mem_fishburnGe2Indec ha.1 ha.2 hv
    have hfin_piece : ∀ a ∈ Finset.Ico 2 k, (piece a).Finite := fun a _ =>
      (fishburnGe2Indec_finite _).image _
    have hdisj_piece : ∀ a1 ∈ Finset.Ico 2 k, ∀ a2 ∈ Finset.Ico 2 k, a1 ≠ a2 →
        Disjoint (piece a1) (piece a2) := by
      intro a1 ha1 a2 ha2 hne
      rw [Set.disjoint_left]
      rintro w ⟨v1, _, rfl⟩ ⟨v2, _, heq⟩
      have h0 := congrArg (fun l => l.headD 0) heq
      simp only [lift41523, List.cons_append, List.headD_cons] at h0
      exact hne h0.symm
    have hdisj_top : Disjoint ({topWord k} : Set (List ℕ)) (⋃ a ∈ (Finset.Ico 2 k : Set ℕ), piece a) := by
      rw [Set.disjoint_left]
      rintro w rfl hw
      simp only [Set.mem_iUnion, Finset.mem_coe, piece, Set.mem_image] at hw
      obtain ⟨a, ha, v, _, heq⟩ := hw
      rw [Finset.mem_Ico] at ha
      have h0 := congrArg (fun l => l.headD 0) heq
      simp only [lift41523, topWord, List.cons_append, List.headD_cons] at h0
      omega
    have hfin_union : (⋃ a ∈ (Finset.Ico 2 k : Set ℕ), piece a).Finite :=
      finite_biUnion_finset (Finset.Ico 2 k) piece hfin_piece
    rw [hunion, Set.ncard_union_eq hdisj_top (Set.finite_singleton _) hfin_union,
      Set.ncard_singleton, ncard_biUnion_finset (Finset.Ico 2 k) piece hfin_piece hdisj_piece]
    have hsum : ∑ a ∈ Finset.Ico 2 k, (piece a).ncard = ∑ a ∈ Finset.Ico 2 k, 2 ^ (k - a - 1) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_Ico] at ha
      rw [(Set.ncard_image_iff (fishburnGe2Indec_finite _)).mpr (lift41523_injOn ha.1 ha.2),
        ih (k - a + 1) (by omega) (by omega)]
      congr 1
    rw [hsum]
    exact sum_pow2_Ico k hk

lemma fishburnIndec_41523_card (k : ℕ) (hk : 1 ≤ k) :
    (fishburnIndec k [4, 1, 5, 2, 3]).ncard = indecCount k := by
  by_cases hk3 : k < 3
  · interval_cases k
    · exact fishburn_indec_small_1 [4, 1, 5, 2, 3] (by decide)
    · exact fishburn_indec_small_2 [4, 1, 5, 2, 3] (by decide)
  · push_neg at hk3
    let half2 : Set (List ℕ) := lift41523 2 '' fishburnGe2Indec (k - 1)
    have hunion : fishburnGe2Indec k = fishburnIndec k [4, 1, 5, 2, 3] ∪ half2 := by
      ext w
      simp only [Set.mem_union, half2, Set.mem_image]
      constructor
      · intro hw
        rcases fishburnGe2Indec_decomp (by omega) hw with rfl | ⟨a, ha, v, hv, rfl⟩
        · left
          have hmem := topWord_mem_fishburnGe2Indec (k := k) (by omega)
          refine ⟨⟨hmem.1, ?_, hmem.2.2.1, hmem.2.2.2.1⟩, hmem.2.2.2.2.1, hmem.2.2.2.2.2⟩
          intro i j hij hj
          have htl : (topWord k).length = k := topWord_length (by omega)
          rw [htl] at hj
          simp only [List.getD_eq_getElem _ _ (by omega : i < (topWord k).length),
            List.getD_eq_getElem _ _ (by omega : j < (topWord k).length),
            List.getD_eq_getElem _ _ (by omega : i + 1 < (topWord k).length)]
          rw [topWord_getElem (by omega) i (by omega), topWord_getElem (by omega) j hj,
            topWord_getElem (by omega) (i + 1) (by omega)]
          split_ifs <;> omega
        · rw [Finset.mem_Ico] at ha
          by_cases ha2 : a = 2
          · right
            subst ha2
            refine ⟨v, by simpa [show k - 2 + 1 = k - 1 by omega] using hv, rfl⟩
          · left
            have ha3 : 3 ≤ a := by omega
            have hmem := lift41523_mem_fishburnGe2Indec ha.1 ha.2 hv
            refine ⟨⟨hmem.1, ?_, hmem.2.2.1, hmem.2.2.2.1⟩, hmem.2.2.2.2.1, hmem.2.2.2.2.2⟩
            -- Since w[0] = a >= 3, w[1] = 1, so w[j] >= 2 for all j > i + 1 >= 1!
            have hwlen : (lift41523 a v).length = k := by rw [hmem.1.length_eq, List.length_range']
            have hnodup : (lift41523 a v).Nodup := hmem.1.nodup_iff.mpr List.nodup_range'
            have hw1 : (lift41523 a v)[1]'(by omega) = 1 := by
              rw [lift41523_getElem_prefix ha.1 v 1 (by omega)]; simp
            intro i j hij hj
            have hwj_ge2 : 2 ≤ (lift41523 a v).getD j 0 := by
              rw [List.getD_eq_getElem _ _ hj]
              have hge1 : 1 ≤ (lift41523 a v)[j]'hj := by
                have := hmem.1.subset (List.getElem_mem hj); rw [List.mem_range'] at this; omega
              have hne1 : (lift41523 a v)[j]'hj ≠ 1 := fun h => by
                have := (List.Nodup.getElem_inj_iff hnodup).mp (show (lift41523 a v)[j]'hj = (lift41523 a v)[1]'(by omega) by rw [h, hw1])
                omega
              omega
            exact hmem.2.1 i j hij hj hwj_ge2
      · rintro (hw | ⟨v, hv, rfl⟩)
        · exact ⟨hw.1.1, fun i j hij hj _ => hw.1.2.1 i j hij hj, hw.1.2.2.1, hw.1.2.2.2, hw.2.1, hw.2.2⟩
        · exact lift41523_mem_fishburnGe2Indec (a := 2) (by omega) (by omega)
            (by simpa [show k - 2 + 1 = k - 1 by omega] using hv)
    have hdisj : Disjoint (fishburnIndec k [4, 1, 5, 2, 3]) half2 := by
      rw [Set.disjoint_left]
      rintro w hw ⟨v, _, rfl⟩
      have hw0 := (fishburn_indec_head_ge3_and_snd_eq1 hk3 hw.1.1 hw.1.2.1 hw.1.2.2.1 hw.2.2).1
      rw [lift41523_getElem_prefix (by omega) v 0 (by omega)] at hw0
      simp at hw0
    have hcard := congrArg Set.ncard hunion
    rw [Set.ncard_union_eq hdisj (fishburnIndec_finite k _) ((fishburnGe2Indec_finite _).image _),
      fishburnGe2Indec_card k (by omega)] at hcard
    have hcard2 : half2.ncard = 2 ^ (k - 3) := by
      have hinj : Set.InjOn (lift41523 2) (fishburnGe2Indec (k - 1)) := by
        simpa [show k - 2 + 1 = k - 1 by omega] using lift41523_injOn (k := k) (a := 2) (by omega) (by omega)
      rw [(Set.ncard_image_iff (fishburnGe2Indec_finite _)).mpr hinj,
        fishburnGe2Indec_card (k - 1) (by omega)]
      congr 1
    rw [hcard2] at hcard
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    simp only [indecCount, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, pow_succ'] at hcard ⊢
    omega

lemma fishburnAvoiders_41523 (n : ℕ) :
    (fishburnAvoiders n [4, 1, 5, 2, 3]).ncard = pellSeq n := by
  apply fishburnAvoiders_eq_pellSeq_of_indec [4, 1, 5, 2, 3] (m := 5) (by decide) (by omega)
  · intro r hr1 hr2; simp only [List.length_cons, List.length_nil] at hr2
    interval_cases r
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨2, by decide⟩, by decide, by decide⟩
  · exact fishburnIndec_41523_card

/-! Stage 4d: Fishburn indecomposable class for [3, 1, 4, 5, 2] -/

def topWord31452 (k : ℕ) : List ℕ :=
  k :: List.range' 1 (k - 1)

def lift31452 (a pos : ℕ) (u : List ℕ) : List ℕ :=
  a :: List.range' 1 pos ++ [u.headD 0 + a - 1] ++
    List.range' (pos + 1) (a - 2 - pos) ++ [a - 1] ++ (u.drop 2).map (· + (a - 1))

lemma fishburnIndec_ge2_head_snd {m : ℕ} (hm : 2 ≤ m) {pat : List ℕ} {u : List ℕ}
    (hu : u ∈ fishburnIndec m pat) :
    2 ≤ u[0]'(by rw [hu.1.1.length_eq, List.length_range']; omega) ∧
    u[1]'(by rw [hu.1.1.length_eq, List.length_range']; omega) = 1 := by
  obtain ⟨⟨hperm, hF, h321, _⟩, _, hindec⟩ := hu
  have hulen : u.length = m := by rw [hperm.length_eq, List.length_range']
  have hnodup : u.Nodup := hperm.nodup_iff.mpr List.nodup_range'
  have hu_mem : ∀ x ∈ u, 1 ≤ x ∧ x ≤ m := fun x hx => by
    have := hperm.subset hx; rw [List.mem_range'] at this; omega
  by_cases hm3 : 3 ≤ m
  · obtain ⟨h1, h2⟩ := fishburn_indec_head_ge3_and_snd_eq1 hm3 hperm hF h321 hindec
    exact ⟨by omega, h2⟩
  · have hm2 : m = 2 := by omega
    subst hm2
    have hu0 : 2 ≤ u[0]'(by omega) := by
      by_contra hlt; push_neg at hlt
      have hu01 : u[0]'(by omega) = 1 := by have := (hu_mem _ (List.getElem_mem (by omega : 0 < u.length))).1; omega
      obtain ⟨i, hi1, hi2⟩ := hindec 1 (by omega) (by omega)
      have hi0 : i.val = 0 := by omega
      have : u[i] = u[0]'(by omega) := by simp only [Fin.getElem_fin, hi0]
      omega
    have hu0_eq : u[0]'(by omega) = 2 := by
      have := (hu_mem _ (List.getElem_mem (by omega : 0 < u.length))).2; omega
    have hu1_eq : u[1]'(by omega) = 1 := by
      have hne : u[1]'(by omega) ≠ u[0]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
      have := hu_mem _ (List.getElem_mem (by omega : 1 < u.length)); omega
    exact ⟨hu0, hu1_eq⟩

lemma topWord31452_length {k : ℕ} (hk : 1 ≤ k) : (topWord31452 k).length = k := by
  simp [topWord31452]; omega

lemma topWord31452_getElem {k : ℕ} (hk : 1 ≤ k) (i : ℕ) (hi : i < k) :
    (topWord31452 k)[i]'(by rw [topWord31452_length hk]; exact hi) = if i = 0 then k else i := by
  cases i with
  | zero => simp [topWord31452]
  | succ i => simp [topWord31452]; omega

lemma topWord31452_mem_indec {k : ℕ} (hk : 3 ≤ k) :
    topWord31452 k ∈ fishburnIndec k [3, 1, 4, 5, 2] := by
  have hlen : (topWord31452 k).length = k := topWord31452_length (by omega)
  have hperm : (topWord31452 k).Perm (List.range' 1 k) := by
    have h1 : List.range' 1 k = List.range' 1 (k - 1) ++ [k] := by
      have h := List.range'_append (s := 1) (m := k - 1) (n := 1) (step := 1)
      simp only [one_mul, show 1 + (k - 1) = k by omega, show k - 1 + 1 = k by omega] at h
      simpa using h.symm
    rw [h1, topWord31452]
    exact (List.perm_append_singleton k (List.range' 1 (k - 1))).symm
  have hF : isFishburn (topWord31452 k) := by
    intro i j hij hj
    rw [hlen] at hj
    simp only [List.getD_eq_getElem _ _ (by omega : i < (topWord31452 k).length),
      List.getD_eq_getElem _ _ (by omega : j < (topWord31452 k).length),
      List.getD_eq_getElem _ _ (by omega : i + 1 < (topWord31452 k).length)]
    rw [topWord31452_getElem (by omega) i (by omega), topWord31452_getElem (by omega) j hj,
      topWord31452_getElem (by omega) (i + 1) (by omega)]
    split_ifs <;> omega
  have h321 : ¬ occurs [3, 2, 1] (topWord31452 k) := by
    rw [occurs_iff_strictMono (by decide : ([3, 2, 1] : List ℕ).Perm (List.range' 1 3))]
    rintro ⟨f, hf, hval⟩
    have h01 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val := hf (by decide)
    have h12 : (f ⟨1, by decide⟩).val < (f ⟨2, by decide⟩).val := hf (by decide)
    have hv21 : (topWord31452 k)[f ⟨2, by decide⟩] < (topWord31452 k)[f ⟨1, by decide⟩] :=
      hval (i := ⟨2, by decide⟩) (j := ⟨1, by decide⟩) (by decide)
    simp only [Fin.getElem_fin] at hv21
    rw [topWord31452_getElem (by omega) _ (by omega), topWord31452_getElem (by omega) _ (by omega)] at hv21
    split_ifs at hv21 <;> omega
  have hpat : ¬ occurs [3, 1, 4, 5, 2] (topWord31452 k) := by
    rw [occurs_iff_strictMono (by decide : ([3, 1, 4, 5, 2] : List ℕ).Perm (List.range' 1 5))]
    rintro ⟨f, hf, hval⟩
    have h02 : (f ⟨0, by decide⟩).val < (f ⟨2, by decide⟩).val := hf (by decide)
    have h24 : (f ⟨2, by decide⟩).val < (f ⟨4, by decide⟩).val := hf (by decide)
    have hv42 : (topWord31452 k)[f ⟨4, by decide⟩] < (topWord31452 k)[f ⟨2, by decide⟩] :=
      hval (i := ⟨4, by decide⟩) (j := ⟨2, by decide⟩) (by decide)
    simp only [Fin.getElem_fin] at hv42
    rw [topWord31452_getElem (by omega) _ (by omega), topWord31452_getElem (by omega) _ (by omega)] at hv42
    split_ifs at hv42 <;> omega
  have hindec : isSumIndecomp (topWord31452 k) := by
    intro r hr1 hr2
    rw [hlen] at hr2
    refine ⟨⟨0, by omega⟩, by simp only; omega, ?_⟩
    simp only [Fin.getElem_fin]
    rw [topWord31452_getElem (by omega) 0 (by omega)]; simp only [ite_true]; omega
  exact ⟨⟨hperm, hF, h321, hpat⟩, by simp [topWord31452], hindec⟩

lemma lift31452_length {a pos : ℕ} (ha : 3 ≤ a) (hpos1 : 1 ≤ pos) (hpos2 : pos ≤ a - 2)
    {u : List ℕ} (hu : 2 ≤ u.length) :
    (lift31452 a pos u).length = a + u.length - 1 := by
  simp [lift31452]; omega

lemma lift31452_getElem {a pos : ℕ} (ha : 3 ≤ a) (hpos1 : 1 ≤ pos) (hpos2 : pos ≤ a - 2)
    {u : List ℕ} (hu : 2 ≤ u.length) (i : ℕ) (hi : i < a + u.length - 1) :
    (lift31452 a pos u)[i]'(by rw [lift31452_length ha hpos1 hpos2 hu]; exact hi) =
      if i = 0 then a
      else if i ≤ pos then i
      else if i = pos + 1 then u[0]'(by omega) + a - 1
      else if i < a then i - 1
      else if i = a then a - 1
      else u[i - a + 1]'(by omega) + (a - 1) := by
  unfold lift31452
  have hu_head : u.headD 0 = u[0]'(by omega) := by
    cases u with
    | nil => simp at hu
    | cons x xs => simp
  have hl1 : (a :: List.range' 1 pos).length = pos + 1 := by simp
  have hl2 : (a :: List.range' 1 pos ++ [u.headD 0 + a - 1]).length = pos + 2 := by simp
  have hl3 : (a :: List.range' 1 pos ++ [u.headD 0 + a - 1] ++ List.range' (pos + 1) (a - 2 - pos)).length = a := by
    simp; omega
  have hl4 : (a :: List.range' 1 pos ++ [u.headD 0 + a - 1] ++ List.range' (pos + 1) (a - 2 - pos) ++ [a - 1]).length = a + 1 := by
    simp; omega
  by_cases hi0 : i = 0
  · subst hi0; simp
  · rw [if_neg hi0]
    by_cases hipos : i ≤ pos
    · rw [if_pos hipos]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      cases i with
      | zero => omega
      | succ i => simp; omega
    · rw [if_neg hipos]
      by_cases hip1 : i = pos + 1
      · rw [if_pos hip1]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [hl1, hip1, Nat.sub_self, List.getElem_singleton, hu_head]
      · rw [if_neg hip1]
        by_cases hia : i < a
        · rw [if_pos hia]
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_right (by omega)]
          simp only [hl2, List.getElem_range']; omega
        · rw [if_neg hia]
          by_cases hiaeq : i = a
          · rw [if_pos hiaeq]
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp [hl3, hiaeq]
          · rw [if_neg hiaeq]
            rw [List.getElem_append_right (by omega)]
            simp only [hl4, List.getElem_map, List.getElem_drop]
            congr 1; congr 1; omega

lemma lift31452_perm {k a pos : ℕ} (ha : 3 ≤ a) (hak : a < k)
    (hpos1 : 1 ≤ pos) (hpos2 : pos ≤ a - 2)
    {u : List ℕ} (hu : u ∈ fishburnIndec (k - a + 1) [3, 1, 4, 5, 2]) :
    (lift31452 a pos u).Perm (List.range' 1 k) := by
  have hulen : u.length = k - a + 1 := by rw [hu.1.1.length_eq, List.length_range']
  obtain ⟨_, hu1_eq1⟩ := fishburnIndec_ge2_head_snd (by omega) hu
  have hu_split : u = u[0]'(by omega) :: 1 :: u.drop 2 := by
    cases u with
    | nil => simp at hulen
    | cons x xs =>
      cases xs with
      | nil => simp at hulen; omega
      | cons y ys =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.drop_succ_cons, List.drop_zero] at hu1_eq1 ⊢
        rw [hu1_eq1]
  have hu_drop_perm : (u[0]'(by omega) :: u.drop 2).Perm (List.range' 2 (k - a)) := by
    have h1 : (1 :: (u[0]'(by omega) :: u.drop 2)).Perm (1 :: List.range' 2 (k - a)) := by
      have hsw : (1 :: u[0]'(by omega) :: u.drop 2).Perm (u[0]'(by omega) :: 1 :: u.drop 2) :=
        List.Perm.swap _ _ _
      have hr : List.range' 1 (k - a + 1) = 1 :: List.range' 2 (k - a) := List.range'_succ
      rw [← hu_split] at hsw
      rw [← hr]
      exact hsw.trans hu.1.1
    exact h1.cons_inv
  have hmap_u : ((u[0]'(by omega) :: u.drop 2).map (· + (a - 1))).Perm (List.range' (a + 1) (k - a)) := by
    have h1 := hu_drop_perm.map (· + (a - 1))
    have h2 : (List.range' 2 (k - a)).map (· + (a - 1)) = List.range' (a + 1) (k - a) := by
      apply List.ext_getElem; · simp
      · intro i hi1 hi2; simp; omega
    rwa [h2] at h1
  have hu_head : u.headD 0 + a - 1 = u[0]'(by omega) + (a - 1) := by
    cases u with
    | nil => simp at hulen
    | cons x xs => simp; omega
  have hrange_a : List.range' 1 pos ++ List.range' (pos + 1) (a - 2 - pos) ++ [a - 1] ++ [a] = List.range' 1 a := by
    have h1 : List.range' 1 pos ++ List.range' (pos + 1) (a - 2 - pos) = List.range' 1 (a - 2) := by
      have h := List.range'_append (s := 1) (m := pos) (n := a - 2 - pos) (step := 1)
      simp only [one_mul, show 1 + pos = pos + 1 by omega, show pos + (a - 2 - pos) = a - 2 by omega] at h
      exact h
    have h2 : List.range' 1 (a - 2) ++ [a - 1] = List.range' 1 (a - 1) := by
      have h := List.range'_append (s := 1) (m := a - 2) (n := 1) (step := 1)
      simp only [one_mul, show 1 + (a - 2) = a - 1 by omega, show a - 2 + 1 = a - 1 by omega] at h
      simpa using h
    have h3 : List.range' 1 (a - 1) ++ [a] = List.range' 1 a := by
      have h := List.range'_append (s := 1) (m := a - 1) (n := 1) (step := 1)
      simp only [one_mul, show 1 + (a - 1) = a by omega, show a - 1 + 1 = a by omega] at h
      simpa using h
    rw [h1, h2, h3]
  have hrange_k : List.range' 1 a ++ List.range' (a + 1) (k - a) = List.range' 1 k := by
    have h := List.range'_append (s := 1) (m := a) (n := k - a) (step := 1)
    simp only [one_mul, show 1 + a = a + 1 by omega, show a + (k - a) = k by omega] at h
    exact h
  have hp1 : (lift31452 a pos u).Perm
      ((List.range' 1 pos ++ List.range' (pos + 1) (a - 2 - pos) ++ [a - 1] ++ [a]) ++
        ((u[0]'(by omega) :: u.drop 2).map (· + (a - 1)))) := by
    unfold lift31452
    rw [hu_head, List.map_cons, List.perm_iff_count]
    intro x
    simp only [List.count_append, List.count_cons]
    ring
  rw [hrange_a] at hp1
  exact hp1.trans ((List.Perm.append_left _ hmap_u).trans (by rw [hrange_k]))

lemma lift31452_isFishburn {k a pos : ℕ} (ha : 3 ≤ a) (hak : a < k)
    (hpos1 : 1 ≤ pos) (hpos2 : pos ≤ a - 2)
    {u : List ℕ} (hu : u ∈ fishburnIndec (k - a + 1) [3, 1, 4, 5, 2]) :
    isFishburn (lift31452 a pos u) := by
  have hulen : u.length = k - a + 1 := by rw [hu.1.1.length_eq, List.length_range']
  obtain ⟨hu0_ge2, _⟩ := fishburnIndec_ge2_head_snd (by omega) hu
  have hwlen : (lift31452 a pos u).length = k := by
    rw [lift31452_length ha hpos1 hpos2 (by omega), hulen]; omega
  have hget : ∀ i (hi : i < k),
      (lift31452 a pos u)[i]'(by rw [hwlen]; exact hi) =
        if i = 0 then a
        else if i ≤ pos then i
        else if i = pos + 1 then u[0]'(by omega) + a - 1
        else if i < a then i - 1
        else if i = a then a - 1
        else u[i - a + 1]'(by omega) + (a - 1) := fun i hi =>
    lift31452_getElem ha hpos1 hpos2 (by omega) i (by omega)
  intro i j hij hj
  rw [hwlen] at hj
  simp only [List.getD_eq_getElem _ _ (by omega : i < (lift31452 a pos u).length),
    List.getD_eq_getElem _ _ (by omega : j < (lift31452 a pos u).length),
    List.getD_eq_getElem _ _ (by omega : i + 1 < (lift31452 a pos u).length)]
  rw [hget i (by omega), hget j hj, hget (i + 1) (by omega)]
  rintro ⟨heq, hlt⟩
  by_cases hi0 : i = 0
  · simp only [hi0, ite_true, show (0 : ℕ) + 1 ≠ 0 by omega, show (0 : ℕ) + 1 ≤ pos by omega, ite_false] at heq hlt
    omega
  · simp only [hi0, ite_false] at heq
    by_cases hipos : i ≤ pos
    · simp only [hipos, ite_true] at heq; split_ifs at heq <;> omega
    · simp only [hipos, ite_false] at heq
      by_cases hip1 : i = pos + 1
      · simp only [hip1, ite_true] at heq
        simp only [show i + 1 ≠ 0 by omega, show ¬ i + 1 ≤ pos by omega, show i + 1 ≠ pos + 1 by omega, ite_false] at hlt
        rw [← heq] at hlt
        by_cases hia1 : i + 1 < a
        · simp only [hia1, ite_true] at hlt; omega
        · have hia_eq : i + 1 = a := by omega
          rw [if_neg hia1, if_pos hia_eq] at hlt; omega
      · simp only [hip1, ite_false] at heq
        by_cases hia : i < a
        · simp only [hia, ite_true] at heq; split_ifs at heq <;> omega
        · simp only [hia, ite_false] at heq
          by_cases hiaeq : i = a
          · simp only [hiaeq, ite_true] at heq; split_ifs at heq <;> omega
          · simp only [hiaeq, ite_false] at heq
            simp only [show j ≠ 0 by omega, show ¬ j ≤ pos by omega, show j ≠ pos + 1 by omega,
              show ¬ j < a by omega, show j ≠ a by omega, ite_false] at heq hlt
            simp only [show i + 1 ≠ 0 by omega, show ¬ i + 1 ≤ pos by omega, show i + 1 ≠ pos + 1 by omega,
              show ¬ i + 1 < a by omega, show i + 1 ≠ a by omega, ite_false] at hlt
            have hFu := hu.1.2.1 (i - a + 1) (j - a + 1) (by omega) (by omega)
            simp only [List.getD_eq_getElem _ _ (by omega : i - a + 1 < u.length),
              List.getD_eq_getElem _ _ (by omega : j - a + 1 < u.length),
              List.getD_eq_getElem _ _ (by omega : i - a + 1 + 1 < u.length)] at hFu
            have hidx : i + 1 - a + 1 = i - a + 1 + 1 := by omega
            have hval_eq : u[i - a + 1 + 1]'(by omega) = u[i + 1 - a + 1]'(by omega) := by congr 1; exact hidx.symm
            exact hFu ⟨by omega, by rw [hval_eq]; omega⟩

lemma lift31452_av321 {k a pos : ℕ} (ha : 3 ≤ a) (hak : a < k)
    (hpos1 : 1 ≤ pos) (hpos2 : pos ≤ a - 2)
    {u : List ℕ} (hu : u ∈ fishburnIndec (k - a + 1) [3, 1, 4, 5, 2]) :
    ¬ occurs [3, 2, 1] (lift31452 a pos u) := by
  have hulen : u.length = k - a + 1 := by rw [hu.1.1.length_eq, List.length_range']
  have hunodup : u.Nodup := hu.1.1.nodup_iff.mpr List.nodup_range'
  have hu_mem : ∀ x ∈ u, 1 ≤ x ∧ x ≤ k - a + 1 := fun x hx => by
    have := hu.1.1.subset hx; rw [List.mem_range'] at this; omega
  obtain ⟨hu0_ge2, hu1_eq1⟩ := fishburnIndec_ge2_head_snd (by omega) hu
  have hu_tail_ge2 : ∀ t (ht : t < u.length), 2 ≤ t → 2 ≤ u[t]'ht := fun t ht ht2 => by
    have hge1 := (hu_mem _ (List.getElem_mem ht)).1
    have hne1 : u[t]'ht ≠ 1 := fun h => by
      have := (List.Nodup.getElem_inj_iff hunodup).mp (show u[t]'ht = u[1]'(by omega) by rw [h, hu1_eq1]); omega
    omega
  have hwlen : (lift31452 a pos u).length = k := by
    rw [lift31452_length ha hpos1 hpos2 (by omega), hulen]; omega
  have hget : ∀ i (hi : i < k),
      (lift31452 a pos u)[i]'(by rw [hwlen]; exact hi) =
        if i = 0 then a
        else if i ≤ pos then i
        else if i = pos + 1 then u[0]'(by omega) + a - 1
        else if i < a then i - 1
        else if i = a then a - 1
        else u[i - a + 1]'(by omega) + (a - 1) := fun i hi =>
    lift31452_getElem ha hpos1 hpos2 (by omega) i (by omega)
  have hgt_a_iff : ∀ t (ht : t < k),
      a < (lift31452 a pos u)[t]'(by rw [hwlen]; exact ht) ↔ t = pos + 1 ∨ a < t := by
    intro t ht; rw [hget t ht]; constructor
    · intro h; split_ifs at h <;> omega
    · rintro (rfl | hta)
      · simp only [show pos + 1 ≠ 0 by omega, show ¬ pos + 1 ≤ pos by omega, ite_true, ite_false]; omega
      · simp only [show t ≠ 0 by omega, show ¬ t ≤ pos by omega, show t ≠ pos + 1 by omega,
          show ¬ t < a by omega, show t ≠ a by omega, ite_false]
        have := hu_tail_ge2 (t - a + 1) (by omega) (by omega); omega
  have hsmall_mono : ∀ s t (hs : s < k) (ht : t < k), s < t →
      (lift31452 a pos u)[s]'(by rw [hwlen]; exact hs) < a →
      (lift31452 a pos u)[t]'(by rw [hwlen]; exact ht) < a →
      (lift31452 a pos u)[s]'(by rw [hwlen]; exact hs) < (lift31452 a pos u)[t]'(by rw [hwlen]; exact ht) := by
    intro s t hs ht hst hsa hta
    have hs_not : ¬ (s = pos + 1 ∨ a < s) := fun h => by have := (hgt_a_iff s hs).mpr h; omega
    have ht_not : ¬ (t = pos + 1 ∨ a < t) := fun h => by have := (hgt_a_iff t ht).mpr h; omega
    rw [hget s hs] at hsa ⊢; rw [hget t ht] at hta ⊢
    split_ifs at hsa hta ⊢ <;> omega
  rw [occurs_iff_strictMono (by decide : ([3, 2, 1] : List ℕ).Perm (List.range' 1 3))]
  rintro ⟨f, hf, hval⟩
  have h01 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val := hf (by decide)
  have h12 : (f ⟨1, by decide⟩).val < (f ⟨2, by decide⟩).val := hf (by decide)
  have hv10 : (lift31452 a pos u)[f ⟨1, by decide⟩] < (lift31452 a pos u)[f ⟨0, by decide⟩] :=
    hval (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩) (by decide)
  have hv21 : (lift31452 a pos u)[f ⟨2, by decide⟩] < (lift31452 a pos u)[f ⟨1, by decide⟩] :=
    hval (i := ⟨2, by decide⟩) (j := ⟨1, by decide⟩) (by decide)
  simp only [Fin.getElem_fin] at hv10 hv21
  have hf0_lt : (f ⟨0, by decide⟩).val < k := by have := (f ⟨0, by decide⟩).isLt; omega
  have hf1_lt : (f ⟨1, by decide⟩).val < k := by have := (f ⟨1, by decide⟩).isLt; omega
  have hf2_lt : (f ⟨2, by decide⟩).val < k := by have := (f ⟨2, by decide⟩).isLt; omega
  have hf0_gt : a < (lift31452 a pos u)[(f ⟨0, by decide⟩).val]'(f ⟨0, by decide⟩).isLt := by
    by_contra hle; push_neg at hle
    have := hsmall_mono _ _ hf1_lt hf2_lt h12 (by omega) (by omega); omega
  have hf1_gt : a < (lift31452 a pos u)[(f ⟨1, by decide⟩).val]'(f ⟨1, by decide⟩).isLt := by
    by_contra hle; push_neg at hle
    have h1ne : (lift31452 a pos u)[(f ⟨1, by decide⟩).val]'(f ⟨1, by decide⟩).isLt ≠ a := by
      have hnot : ¬ ((f ⟨1, by decide⟩).val = pos + 1 ∨ a < (f ⟨1, by decide⟩).val) :=
        fun h => by have := (hgt_a_iff _ hf1_lt).mpr h; omega
      rw [hget _ hf1_lt]; split_ifs <;> omega
    have := hsmall_mono _ _ hf1_lt hf2_lt h12 (by omega) (by omega); omega
  have hf0_pos := (hgt_a_iff _ hf0_lt).mp hf0_gt
  have hf1_pos := (hgt_a_iff _ hf1_lt).mp hf1_gt
  have hf1_a : a < (f ⟨1, by decide⟩).val := by omega
  have hf2_a : a < (f ⟨2, by decide⟩).val := by omega
  let g0 : ℕ := if (f ⟨0, by decide⟩).val = pos + 1 then 0 else (f ⟨0, by decide⟩).val - a + 1
  let g1 : ℕ := (f ⟨1, by decide⟩).val - a + 1
  let g2 : ℕ := (f ⟨2, by decide⟩).val - a + 1
  have hg0_lt : g0 < u.length := by dsimp [g0]; split_ifs <;> omega
  have hg1_lt : g1 < u.length := by dsimp [g1]; omega
  have hg2_lt : g2 < u.length := by dsimp [g2]; omega
  have hg01 : g0 < g1 := by
    dsimp only [g0, g1]; rcases hf0_pos with h0p | h0a
    · rw [if_pos h0p]; omega
    · rw [if_neg (by omega)]; omega
  have hg12 : g1 < g2 := by dsimp only [g1, g2]; omega
  have hg0_val : (lift31452 a pos u)[(f ⟨0, by decide⟩).val]'(f ⟨0, by decide⟩).isLt = u[g0]'hg0_lt + (a - 1) := by
    rw [hget _ hf0_lt]
    rcases hf0_pos with h0p | h0a
    · simp only [g0, h0p, ite_true, show pos + 1 ≠ 0 by omega, show ¬ pos + 1 ≤ pos by omega, ite_false]; omega
    · simp only [g0, show (f ⟨0, by decide⟩).val ≠ pos + 1 by omega, show (f ⟨0, by decide⟩).val ≠ 0 by omega,
        show ¬ (f ⟨0, by decide⟩).val ≤ pos by omega, show ¬ (f ⟨0, by decide⟩).val < a by omega,
        show (f ⟨0, by decide⟩).val ≠ a by omega, ite_false]
  have hg1_val : (lift31452 a pos u)[(f ⟨1, by decide⟩).val]'(f ⟨1, by decide⟩).isLt = u[g1]'hg1_lt + (a - 1) := by
    rw [hget _ hf1_lt]
    simp only [g1, show (f ⟨1, by decide⟩).val ≠ 0 by omega, show ¬ (f ⟨1, by decide⟩).val ≤ pos by omega,
      show (f ⟨1, by decide⟩).val ≠ pos + 1 by omega, show ¬ (f ⟨1, by decide⟩).val < a by omega,
      show (f ⟨1, by decide⟩).val ≠ a by omega, ite_false]
  have hg2_val : (lift31452 a pos u)[(f ⟨2, by decide⟩).val]'(f ⟨2, by decide⟩).isLt = u[g2]'hg2_lt + (a - 1) := by
    rw [hget _ hf2_lt]
    simp only [g2, show (f ⟨2, by decide⟩).val ≠ 0 by omega, show ¬ (f ⟨2, by decide⟩).val ≤ pos by omega,
      show (f ⟨2, by decide⟩).val ≠ pos + 1 by omega, show ¬ (f ⟨2, by decide⟩).val < a by omega,
      show (f ⟨2, by decide⟩).val ≠ a by omega, ite_false]
  apply hu.1.2.2.1
  rw [occurs_iff_strictMono (by decide : ([3, 2, 1] : List ℕ).Perm (List.range' 1 3))]
  refine ⟨fun idx => match idx.val with
    | 0 => ⟨g0, hg0_lt⟩
    | 1 => ⟨g1, hg1_lt⟩
    | _ => ⟨g2, hg2_lt⟩, ?_, ?_⟩
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp only [Fin.lt_def] at hxy ⊢ <;> omega
  · intro x y hxy; fin_cases x <;> fin_cases y <;>
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hxy ⊢ <;> omega

lemma lift31452_av31452 {k a pos : ℕ} (ha : 3 ≤ a) (hak : a < k)
    (hpos1 : 1 ≤ pos) (hpos2 : pos ≤ a - 2)
    {u : List ℕ} (hu : u ∈ fishburnIndec (k - a + 1) [3, 1, 4, 5, 2]) :
    ¬ occurs [3, 1, 4, 5, 2] (lift31452 a pos u) := by
  have hulen : u.length = k - a + 1 := by rw [hu.1.1.length_eq, List.length_range']
  have hunodup : u.Nodup := hu.1.1.nodup_iff.mpr List.nodup_range'
  have hu_mem : ∀ x ∈ u, 1 ≤ x ∧ x ≤ k - a + 1 := fun x hx => by
    have := hu.1.1.subset hx; rw [List.mem_range'] at this; omega
  obtain ⟨hu0_ge2, hu1_eq1⟩ := fishburnIndec_ge2_head_snd (by omega) hu
  have hu_tail_ge2 : ∀ t (ht : t < u.length), 2 ≤ t → 2 ≤ u[t]'ht := fun t ht ht2 => by
    have hge1 := (hu_mem _ (List.getElem_mem ht)).1
    have hne1 : u[t]'ht ≠ 1 := fun h => by
      have := (List.Nodup.getElem_inj_iff hunodup).mp (show u[t]'ht = u[1]'(by omega) by rw [h, hu1_eq1]); omega
    omega
  have hwlen : (lift31452 a pos u).length = k := by
    rw [lift31452_length ha hpos1 hpos2 (by omega), hulen]; omega
  have hget : ∀ i (hi : i < k),
      (lift31452 a pos u)[i]'(by rw [hwlen]; exact hi) =
        if i = 0 then a
        else if i ≤ pos then i
        else if i = pos + 1 then u[0]'(by omega) + a - 1
        else if i < a then i - 1
        else if i = a then a - 1
        else u[i - a + 1]'(by omega) + (a - 1) := fun i hi =>
    lift31452_getElem ha hpos1 hpos2 (by omega) i (by omega)
  have hgt_a_iff : ∀ t (ht : t < k),
      a < (lift31452 a pos u)[t]'(by rw [hwlen]; exact ht) ↔ t = pos + 1 ∨ a < t := by
    intro t ht; rw [hget t ht]; constructor
    · intro h; split_ifs at h <;> omega
    · rintro (rfl | hta)
      · simp only [show pos + 1 ≠ 0 by omega, show ¬ pos + 1 ≤ pos by omega, ite_true, ite_false]; omega
      · simp only [show t ≠ 0 by omega, show ¬ t ≤ pos by omega, show t ≠ pos + 1 by omega,
          show ¬ t < a by omega, show t ≠ a by omega, ite_false]
        have := hu_tail_ge2 (t - a + 1) (by omega) (by omega); omega
  rw [occurs_iff_strictMono (by decide : ([3, 1, 4, 5, 2] : List ℕ).Perm (List.range' 1 5))]
  rintro ⟨f, hf, hval⟩
  have h01 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val := hf (by decide)
  have h12 : (f ⟨1, by decide⟩).val < (f ⟨2, by decide⟩).val := hf (by decide)
  have h23 : (f ⟨2, by decide⟩).val < (f ⟨3, by decide⟩).val := hf (by decide)
  have h34 : (f ⟨3, by decide⟩).val < (f ⟨4, by decide⟩).val := hf (by decide)
  have hv14 : (lift31452 a pos u)[f ⟨1, by decide⟩] < (lift31452 a pos u)[f ⟨4, by decide⟩] :=
    hval (i := ⟨1, by decide⟩) (j := ⟨4, by decide⟩) (by decide)
  have hv40 : (lift31452 a pos u)[f ⟨4, by decide⟩] < (lift31452 a pos u)[f ⟨0, by decide⟩] :=
    hval (i := ⟨4, by decide⟩) (j := ⟨0, by decide⟩) (by decide)
  have hv02 : (lift31452 a pos u)[f ⟨0, by decide⟩] < (lift31452 a pos u)[f ⟨2, by decide⟩] :=
    hval (i := ⟨0, by decide⟩) (j := ⟨2, by decide⟩) (by decide)
  have hv23 : (lift31452 a pos u)[f ⟨2, by decide⟩] < (lift31452 a pos u)[f ⟨3, by decide⟩] :=
    hval (i := ⟨2, by decide⟩) (j := ⟨3, by decide⟩) (by decide)
  simp only [Fin.getElem_fin] at hv14 hv40 hv02 hv23
  have hf0_lt : (f ⟨0, by decide⟩).val < k := by have := (f ⟨0, by decide⟩).isLt; omega
  have hf1_lt : (f ⟨1, by decide⟩).val < k := by have := (f ⟨1, by decide⟩).isLt; omega
  have hf2_lt : (f ⟨2, by decide⟩).val < k := by have := (f ⟨2, by decide⟩).isLt; omega
  have hf3_lt : (f ⟨3, by decide⟩).val < k := by have := (f ⟨3, by decide⟩).isLt; omega
  have hf4_lt : (f ⟨4, by decide⟩).val < k := by have := (f ⟨4, by decide⟩).isLt; omega
  have hf0_gt : a < (lift31452 a pos u)[(f ⟨0, by decide⟩).val]'(f ⟨0, by decide⟩).isLt := by
    by_contra hle; push_neg at hle
    by_cases hf0_eq : (lift31452 a pos u)[(f ⟨0, by decide⟩).val]'(f ⟨0, by decide⟩).isLt = a
    · have h4not : ¬ ((f ⟨4, by decide⟩).val = pos + 1 ∨ a < (f ⟨4, by decide⟩).val) :=
        fun h => by have := (hgt_a_iff _ hf4_lt).mpr h; omega
      have h2pos := (hgt_a_iff _ hf2_lt).mp (by omega)
      have h3pos := (hgt_a_iff _ hf3_lt).mp (by omega)
      omega
    · have h0not : ¬ ((f ⟨0, by decide⟩).val = pos + 1 ∨ a < (f ⟨0, by decide⟩).val) :=
        fun h => by have := (hgt_a_iff _ hf0_lt).mpr h; omega
      have h1not : ¬ ((f ⟨1, by decide⟩).val = pos + 1 ∨ a < (f ⟨1, by decide⟩).val) :=
        fun h => by have := (hgt_a_iff _ hf1_lt).mpr h; omega
      rw [hget _ hf0_lt] at hle hf0_eq hv40
      rw [hget _ hf1_lt] at hv14
      split_ifs at hle hf0_eq hv14 hv40 <;> omega
  have hf0_pos := (hgt_a_iff _ hf0_lt).mp hf0_gt
  have hf2_pos := (hgt_a_iff _ hf2_lt).mp (by omega)
  have hf2_a : a < (f ⟨2, by decide⟩).val := by omega
  have hf3_a : a < (f ⟨3, by decide⟩).val := by omega
  have hf4_a : a < (f ⟨4, by decide⟩).val := by omega
  let g0 : ℕ := if (f ⟨0, by decide⟩).val = pos + 1 then 0 else (f ⟨0, by decide⟩).val - a + 1
  let g1 : ℕ := if (f ⟨1, by decide⟩).val ≤ a then 1 else (f ⟨1, by decide⟩).val - a + 1
  let g2 : ℕ := (f ⟨2, by decide⟩).val - a + 1
  let g3 : ℕ := (f ⟨3, by decide⟩).val - a + 1
  let g4 : ℕ := (f ⟨4, by decide⟩).val - a + 1
  have hg0_lt : g0 < u.length := by dsimp [g0]; split_ifs <;> omega
  have hg1_lt : g1 < u.length := by dsimp [g1]; split_ifs <;> omega
  have hg2_lt : g2 < u.length := by dsimp [g2]; omega
  have hg3_lt : g3 < u.length := by dsimp [g3]; omega
  have hg4_lt : g4 < u.length := by dsimp [g4]; omega
  have hg01 : g0 < g1 := by
    dsimp only [g0, g1]; rcases hf0_pos with h0p | h0a
    · rw [if_pos h0p]; split_ifs <;> omega
    · rw [if_neg (by omega), if_neg (by omega)]; omega
  have hg12 : g1 < g2 := by
    dsimp only [g1, g2]; split_ifs <;> omega
  have hg23 : g2 < g3 := by dsimp only [g2, g3]; omega
  have hg34 : g3 < g4 := by dsimp only [g3, g4]; omega
  have hg0_val : (lift31452 a pos u)[(f ⟨0, by decide⟩).val]'(f ⟨0, by decide⟩).isLt = u[g0]'hg0_lt + (a - 1) := by
    rw [hget _ hf0_lt]
    rcases hf0_pos with h0p | h0a
    · simp only [g0, h0p, ite_true, show pos + 1 ≠ 0 by omega, show ¬ pos + 1 ≤ pos by omega, ite_false]; omega
    · simp only [g0, show (f ⟨0, by decide⟩).val ≠ pos + 1 by omega, show (f ⟨0, by decide⟩).val ≠ 0 by omega,
        show ¬ (f ⟨0, by decide⟩).val ≤ pos by omega, show ¬ (f ⟨0, by decide⟩).val < a by omega,
        show (f ⟨0, by decide⟩).val ≠ a by omega, ite_false]
  have hg2_val : (lift31452 a pos u)[(f ⟨2, by decide⟩).val]'(f ⟨2, by decide⟩).isLt = u[g2]'hg2_lt + (a - 1) := by
    rw [hget _ hf2_lt]
    simp only [g2, show (f ⟨2, by decide⟩).val ≠ 0 by omega, show ¬ (f ⟨2, by decide⟩).val ≤ pos by omega,
      show (f ⟨2, by decide⟩).val ≠ pos + 1 by omega, show ¬ (f ⟨2, by decide⟩).val < a by omega,
      show (f ⟨2, by decide⟩).val ≠ a by omega, ite_false]
  have hg3_val : (lift31452 a pos u)[(f ⟨3, by decide⟩).val]'(f ⟨3, by decide⟩).isLt = u[g3]'hg3_lt + (a - 1) := by
    rw [hget _ hf3_lt]
    simp only [g3, show (f ⟨3, by decide⟩).val ≠ 0 by omega, show ¬ (f ⟨3, by decide⟩).val ≤ pos by omega,
      show (f ⟨3, by decide⟩).val ≠ pos + 1 by omega, show ¬ (f ⟨3, by decide⟩).val < a by omega,
      show (f ⟨3, by decide⟩).val ≠ a by omega, ite_false]
  have hg4_val : (lift31452 a pos u)[(f ⟨4, by decide⟩).val]'(f ⟨4, by decide⟩).isLt = u[g4]'hg4_lt + (a - 1) := by
    rw [hget _ hf4_lt]
    simp only [g4, show (f ⟨4, by decide⟩).val ≠ 0 by omega, show ¬ (f ⟨4, by decide⟩).val ≤ pos by omega,
      show (f ⟨4, by decide⟩).val ≠ pos + 1 by omega, show ¬ (f ⟨4, by decide⟩).val < a by omega,
      show (f ⟨4, by decide⟩).val ≠ a by omega, ite_false]
  have hg1_lt_g4 : u[g1]'hg1_lt < u[g4]'hg4_lt := by
    by_cases hf1a : (f ⟨1, by decide⟩).val ≤ a
    · simp only [g1, hf1a, ite_true, hu1_eq1]
      have hg4_ge2 : 2 ≤ g4 := by dsimp only [g4]; omega
      have := hu_tail_ge2 g4 hg4_lt hg4_ge2; omega
    · simp only [g1, hf1a, ite_false]
      have hg1_val : (lift31452 a pos u)[(f ⟨1, by decide⟩).val]'(f ⟨1, by decide⟩).isLt =
          u[(f ⟨1, by decide⟩).val - a + 1]'(by omega) + (a - 1) := by
        rw [hget _ hf1_lt]
        simp only [show (f ⟨1, by decide⟩).val ≠ 0 by omega, show ¬ (f ⟨1, by decide⟩).val ≤ pos by omega,
          show (f ⟨1, by decide⟩).val ≠ pos + 1 by omega, show ¬ (f ⟨1, by decide⟩).val < a by omega,
          show (f ⟨1, by decide⟩).val ≠ a by omega, ite_false]
      omega
  have hu40 : u[g4]'hg4_lt < u[g0]'hg0_lt := by omega
  have hu02 : u[g0]'hg0_lt < u[g2]'hg2_lt := by omega
  have hu23 : u[g2]'hg2_lt < u[g3]'hg3_lt := by omega
  apply hu.1.2.2.2
  rw [occurs_iff_strictMono (by decide : ([3, 1, 4, 5, 2] : List ℕ).Perm (List.range' 1 5))]
  refine ⟨fun idx => match idx.val with
    | 0 => ⟨g0, hg0_lt⟩
    | 1 => ⟨g1, hg1_lt⟩
    | 2 => ⟨g2, hg2_lt⟩
    | 3 => ⟨g3, hg3_lt⟩
    | _ => ⟨g4, hg4_lt⟩, ?_, ?_⟩
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp only [Fin.lt_def] at hxy ⊢ <;> omega
  · intro x y hxy; fin_cases x <;> fin_cases y <;>
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hxy ⊢ <;> omega

lemma lift31452_mem_indec {k a pos : ℕ} (ha : 3 ≤ a) (hak : a < k)
    (hpos1 : 1 ≤ pos) (hpos2 : pos ≤ a - 2)
    {u : List ℕ} (hu : u ∈ fishburnIndec (k - a + 1) [3, 1, 4, 5, 2]) :
    lift31452 a pos u ∈ fishburnIndec k [3, 1, 4, 5, 2] := by
  have hulen : u.length = k - a + 1 := by rw [hu.1.1.length_eq, List.length_range']
  obtain ⟨_, hu1_eq1⟩ := fishburnIndec_ge2_head_snd (by omega) hu
  have hwlen : (lift31452 a pos u).length = k := by
    rw [lift31452_length ha hpos1 hpos2 (by omega), hulen]; omega
  have hindec : isSumIndecomp (lift31452 a pos u) := by
    intro r hr1 hr2
    rw [hwlen] at hr2
    by_cases hra : r < a
    · refine ⟨⟨0, by omega⟩, by simp only; omega, ?_⟩
      simp only [Fin.getElem_fin]
      rw [lift31452_getElem ha hpos1 hpos2 (by omega) 0 (by omega)]; simp only [ite_true]; omega
    · push_neg at hra
      obtain ⟨j, hj1, hj2⟩ := hu.2.2 (r - a + 1) (by omega) (by omega)
      simp only [Fin.getElem_fin] at hj2
      by_cases hj0 : j.val = 0
      · refine ⟨⟨pos + 1, by omega⟩, by simp only; omega, ?_⟩
        simp only [Fin.getElem_fin]
        rw [lift31452_getElem ha hpos1 hpos2 (by omega) (pos + 1) (by omega)]
        simp only [show pos + 1 ≠ 0 by omega, show ¬ pos + 1 ≤ pos by omega, ite_true, ite_false]
        have : u[0]'(by omega) = u[j.val]'j.isLt := by congr 1; exact hj0.symm
        omega
      · have hj_ge2 : 2 ≤ j.val := by
          by_contra hlt; have hj1' : j.val = 1 := by omega
          have : u[j.val]'j.isLt = u[1]'(by omega) := by congr 1
          omega
        refine ⟨⟨j.val + a - 1, by omega⟩, by simp only; omega, ?_⟩
        simp only [Fin.getElem_fin]
        rw [lift31452_getElem ha hpos1 hpos2 (by omega) (j.val + a - 1) (by omega)]
        simp only [show j.val + a - 1 ≠ 0 by omega, show ¬ j.val + a - 1 ≤ pos by omega,
          show j.val + a - 1 ≠ pos + 1 by omega, show ¬ j.val + a - 1 < a by omega,
          show j.val + a - 1 ≠ a by omega, ite_false]
        have : u[j.val + a - 1 - a + 1]'(by omega) = u[j.val]'j.isLt := by congr 1; omega
        omega
  exact ⟨⟨lift31452_perm ha hak hpos1 hpos2 hu,
    lift31452_isFishburn ha hak hpos1 hpos2 hu,
    lift31452_av321 ha hak hpos1 hpos2 hu,
    lift31452_av31452 ha hak hpos1 hpos2 hu⟩,
    by intro h; have := congrArg List.length h; rw [hwlen] at this; simp at this; omega, hindec⟩

lemma lift31452_injOn {k a : ℕ} (ha : 3 ≤ a) (hak : a < k) :
    Set.InjOn (fun p : ℕ × List ℕ => lift31452 a p.1 p.2)
      ((Finset.Icc 1 (a - 2) : Set ℕ) ×ˢ fishburnIndec (k - a + 1) [3, 1, 4, 5, 2]) := by
  rintro ⟨pos1, u1⟩ ⟨hpos1, hu1⟩ ⟨pos2, u2⟩ ⟨hpos2, hu2⟩ heq
  dsimp only at hpos1 hu1 hpos2 hu2 heq
  rw [Finset.mem_coe, Finset.mem_Icc] at hpos1 hpos2
  have hu1l : u1.length = k - a + 1 := by rw [hu1.1.1.length_eq, List.length_range']
  have hu2l : u2.length = k - a + 1 := by rw [hu2.1.1.length_eq, List.length_range']
  obtain ⟨hu1_0, hu1_1⟩ := fishburnIndec_ge2_head_snd (by omega) hu1
  obtain ⟨hu2_0, hu2_1⟩ := fishburnIndec_ge2_head_snd (by omega) hu2
  have hpos_eq : pos1 = pos2 := by
    by_contra hne
    have h1 := lift31452_getElem ha hpos1.1 hpos1.2 (by omega : 2 ≤ u1.length) (pos1 + 1) (by omega)
    have h2 := lift31452_getElem ha hpos2.1 hpos2.2 (by omega : 2 ≤ u2.length) (pos1 + 1) (by omega)
    have hget_eq : (lift31452 a pos1 u1)[pos1 + 1]'(by rw [lift31452_length ha hpos1.1 hpos1.2 (by omega)]; omega) =
        (lift31452 a pos2 u2)[pos1 + 1]'(by rw [lift31452_length ha hpos2.1 hpos2.2 (by omega)]; omega) := by
      simp only [heq]
    rw [h1, h2] at hget_eq
    split_ifs at hget_eq <;> omega
  subst hpos_eq
  refine Prod.ext rfl ?_
  dsimp only
  apply List.ext_getElem (by rw [hu1l, hu2l])
  intro i hi1 hi2
  by_cases hi0 : i = 0
  · subst hi0
    have h1 := lift31452_getElem ha hpos1.1 hpos1.2 (by omega : 2 ≤ u1.length) (pos1 + 1) (by omega)
    have h2 := lift31452_getElem ha hpos1.1 hpos1.2 (by omega : 2 ≤ u2.length) (pos1 + 1) (by omega)
    have hget_eq : (lift31452 a pos1 u1)[pos1 + 1]'(by rw [lift31452_length ha hpos1.1 hpos1.2 (by omega)]; omega) =
        (lift31452 a pos1 u2)[pos1 + 1]'(by rw [lift31452_length ha hpos1.1 hpos1.2 (by omega)]; omega) := by
      simp only [heq]
    rw [h1, h2] at hget_eq
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl,
      if_neg (by omega), if_neg (by omega), if_pos rfl] at hget_eq
    omega
  · by_cases hi1' : i = 1
    · subst hi1'; rw [hu1_1, hu2_1]
    · have hl1 : (lift31452 a pos1 u1).length = k := by rw [lift31452_length ha hpos1.1 hpos1.2 (by omega), hu1l]; omega
      have hl2 : (lift31452 a pos1 u2).length = k := by rw [lift31452_length ha hpos1.1 hpos1.2 (by omega), hu2l]; omega
      have h1 := lift31452_getElem ha hpos1.1 hpos1.2 (by omega : 2 ≤ u1.length) (i + a - 1) (by rw [hu1l] at hi1 ⊢; omega)
      have h2 := lift31452_getElem ha hpos1.1 hpos1.2 (by omega : 2 ≤ u2.length) (i + a - 1) (by rw [hu2l] at hi2 ⊢; omega)
      have hget_eq : (lift31452 a pos1 u1)[i + a - 1]'(by rw [hl1]; rw [hu1l] at hi1; omega) =
          (lift31452 a pos1 u2)[i + a - 1]'(by rw [hl2]; rw [hu2l] at hi2; omega) := by
        simp only [heq]
      rw [h1, h2] at hget_eq
      simp only [show i + a - 1 ≠ 0 by omega, show ¬ i + a - 1 ≤ pos1 by omega,
        show i + a - 1 ≠ pos1 + 1 by omega, show ¬ i + a - 1 < a by omega,
        show i + a - 1 ≠ a by omega, ite_false] at hget_eq
      have hidx_eq : i + a - 1 - a + 1 = i := by omega
      have he1 : u1[i + a - 1 - a + 1]'(by rw [hidx_eq]; exact hi1) = u1[i]'hi1 := by congr 1
      have he2 : u2[i + a - 1 - a + 1]'(by rw [hidx_eq]; exact hi2) = u2[i]'hi2 := by congr 1
      rw [he1, he2] at hget_eq; omega

lemma fishburnIndec_31452_unlift_mem {k a p : ℕ} {w : List ℕ}
    (ha : 3 ≤ a) (hak : a < k) (hp1 : 1 < p) (hpa : p < a)
    (hw : w ∈ fishburnIndec k [3, 1, 4, 5, 2])
    (hw_p : a < w[p]'(by rw [hw.1.1.length_eq, List.length_range']; omega))
    (hw_a : w[a]'(by rw [hw.1.1.length_eq, List.length_range']; omega) = a - 1)
    (huniq_gt_a : ∀ t (ht : t < a), t ≠ p → w[t]'(by rw [hw.1.1.length_eq, List.length_range']; omega) ≤ a)
    (hdrop_gt_a : ∀ j (hj : j < (w.drop (a + 1)).length), a < (w.drop (a + 1))[j]'hj) :
    ((w[p]'(by rw [hw.1.1.length_eq, List.length_range']; omega) - (a - 1)) :: 1 ::
      (w.drop (a + 1)).map (· - (a - 1))) ∈ fishburnIndec (k - a + 1) [3, 1, 4, 5, 2] := by
  obtain ⟨⟨hperm, hF, h321, hpat⟩, _, hindec⟩ := hw
  have hwlen : w.length = k := by rw [hperm.length_eq, List.length_range']
  have hnodup : w.Nodup := hperm.nodup_iff.mpr List.nodup_range'
  have hw_mem : ∀ x ∈ w, 1 ≤ x ∧ x ≤ k := fun x hx => by
    have := hperm.subset hx; rw [List.mem_range'] at this; omega
  let u := (w[p]'(by omega) - (a - 1)) :: 1 :: (w.drop (a + 1)).map (· - (a - 1))
  have hulen : u.length = k - a + 1 := by simp [u, List.length_drop, hwlen]; omega
  let embIdx : ℕ → ℕ := fun t => if t = 0 then p else if t = 1 then a else t + a - 1
  have hemb_lt : ∀ t, t < u.length → embIdx t < w.length := fun t ht => by
    dsimp [embIdx]; split_ifs <;> omega
  have hemb_strict : ∀ s t, s < t → embIdx s < embIdx t := fun s t hst => by
    dsimp [embIdx]; split_ifs <;> omega
  have hemb_val : ∀ t (ht : t < u.length),
      w[embIdx t]'(hemb_lt t ht) = if t = 1 then a - 1 else u[t]'ht + (a - 1) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [embIdx, u]; omega
    · by_cases ht1 : t = 1
      · subst ht1; simp only [embIdx, show (1 : ℕ) ≠ 0 by omega, ite_false, ite_true]; exact hw_a
      · simp only [embIdx, ht0, ht1, ite_false]
        have h1 : u[t]'ht = w[t + a - 1]'(by omega) - (a - 1) := by
          have ht_eq : u[t]'ht = u[(t - 2) + 2]'(by omega) := by congr 1; omega
          have hu_eq : u[(t - 2) + 2]'(by omega) = ((w.drop (a + 1)).map (· - (a - 1)))[t - 2]'(by simp [List.length_drop, hwlen]; omega) := by
            simp only [u, List.getElem_cons_succ]
          rw [ht_eq, hu_eq, List.getElem_map, List.getElem_drop]
          congr 1; congr 1; omega
        rw [h1]
        have hgt := hdrop_gt_a (t - 2) (by rw [List.length_drop, hwlen]; omega)
        rw [List.getElem_drop] at hgt
        have hidx : a + 1 + (t - 2) = t + a - 1 := by omega
        simp only [hidx] at hgt; omega
  have hu_ge2_ne1 : ∀ t (ht : t < u.length), t ≠ 1 → 2 ≤ u[t]'ht := by
    intro t ht ht1
    by_cases ht0 : t = 0
    · subst ht0; simp [u]; omega
    · have hvt := hemb_val t ht; simp only [ht1, ite_false] at hvt
      have hgt := hdrop_gt_a (t - 2) (by rw [List.length_drop, hwlen]; omega)
      rw [List.getElem_drop] at hgt
      have hidx : a + 1 + (t - 2) = embIdx t := by dsimp [embIdx]; split_ifs <;> omega
      simp only [hidx] at hgt; omega
  have hu_nodup : u.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext; simp only at heq
    by_contra hne
    by_cases hi1 : i = 1
    · by_cases hj1 : j = 1
      · exact hne (hi1.trans hj1.symm)
      · have h1 : u[i]'hi = 1 := by subst hi1; simp [u]
        have h2 := hu_ge2_ne1 j hj hj1; omega
    · by_cases hj1 : j = 1
      · have h1 := hu_ge2_ne1 i hi hi1
        have h2 : u[j]'hj = 1 := by subst hj1; simp [u]
        omega
      · have hvi := hemb_val i hi; simp only [hi1, ite_false] at hvi
        have hvj := hemb_val j hj; simp only [hj1, ite_false] at hvj
        have hweq : w[embIdx i]'(hemb_lt i hi) = w[embIdx j]'(hemb_lt j hj) := by rw [hvi, hvj, heq]
        have hidx_eq := (List.Nodup.getElem_inj_iff hnodup).mp hweq
        rcases lt_or_gt_of_ne hne with h | h
        · have := hemb_strict i j h; omega
        · have := hemb_strict j i h; omega
  have hu_perm : u.Perm (List.range' 1 (k - a + 1)) := by
    rw [List.perm_ext_iff_of_nodup hu_nodup List.nodup_range']
    have hsub : u.toFinset ⊆ (List.range' 1 (k - a + 1)).toFinset := by
      intro x hx; rw [List.mem_toFinset, List.mem_iff_getElem] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      rw [List.mem_toFinset, List.mem_range']
      by_cases ht1 : t = 1
      · subst ht1; simp [u]
      · have hvt := hemb_val t ht; simp only [ht1, ite_false] at hvt
        have hle := (hw_mem _ (List.getElem_mem (hemb_lt t ht))).2
        have hge2 := hu_ge2_ne1 t ht ht1
        exact ⟨u[t]'ht - 1, by omega, by omega⟩
    have hcard : u.toFinset.card = (List.range' 1 (k - a + 1)).toFinset.card := by
      rw [List.toFinset_card_of_nodup hu_nodup, List.toFinset_card_of_nodup List.nodup_range',
        hulen, List.length_range']
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x; simpa only [List.mem_toFinset] using Finset.ext_iff.mp heq x
  have hu_F : isFishburn u := by
    intro i j hij hj
    rw [hulen] at hj
    simp only [List.getD_eq_getElem _ _ (by omega : i < u.length),
      List.getD_eq_getElem _ _ (by omega : j < u.length),
      List.getD_eq_getElem _ _ (by omega : i + 1 < u.length)]
    rintro ⟨heq, hlt⟩
    by_cases hi0 : i = 0
    · subst hi0; simp [u] at hlt
    · by_cases hi1 : i = 1
      · subst hi1
        have hge2 := hu_ge2_ne1 j (by omega) (by omega)
        have hu1 : u[1]'(by omega) = 1 := rfl
        rw [hu1] at heq; omega
      · have hFw := hF (i + a - 1) (j + a - 1) (by omega) (by omega)
        simp only [List.getD_eq_getElem _ _ (by omega : i + a - 1 < w.length),
          List.getD_eq_getElem _ _ (by omega : j + a - 1 < w.length),
          List.getD_eq_getElem _ _ (by omega : i + a - 1 + 1 < w.length)] at hFw
        have hvi := hemb_val i (by omega); simp only [embIdx, hi0, hi1, ite_false] at hvi
        have hvj := hemb_val j (by omega); simp only [embIdx, show j ≠ 0 by omega, show j ≠ 1 by omega, ite_false] at hvj
        have hvi1 := hemb_val (i + 1) (by omega)
        simp only [embIdx, show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega, ite_false] at hvi1
        have hw_i1 : w[i + a - 1 + 1]'(by omega) = w[i + 1 + a - 1]'(by omega) := by congr 1; omega
        rw [hvi, hvj, hw_i1, hvi1] at hFw
        exact hFw ⟨by omega, by omega⟩
  have hu_av : ∀ pat : List ℕ, ∀ m : ℕ, pat.Perm (List.range' 1 m) → ¬ occurs pat w → ¬ occurs pat u := by
    intro pat m hpat_p hnot hocc
    apply hnot
    rw [occurs_iff_strictMono hpat_p] at hocc ⊢
    obtain ⟨f, hf, hval⟩ := hocc
    refine ⟨fun idx => ⟨embIdx (f idx).val, hemb_lt _ (f idx).isLt⟩, ?_, ?_⟩
    · intro x y hxy; exact hemb_strict _ _ (hf hxy)
    · intro x y hxy
      have hxy' := hval x y hxy
      simp only [Fin.getElem_fin] at hxy' ⊢
      rw [hemb_val _ (f x).isLt, hemb_val _ (f y).isLt]
      by_cases hfx1 : (f x).val = 1
      · rw [if_pos hfx1]
        have hfy1 : (f y).val ≠ 1 := fun h => by
          have e1 : u[(f x).val]'(f x).isLt = 1 := by simp [u, hfx1]
          have e2 : u[(f y).val]'(f y).isLt = 1 := by simp [u, h]
          omega
        rw [if_neg hfy1]; have := hu_ge2_ne1 _ (f y).isLt hfy1; omega
      · rw [if_neg hfx1]
        have hfy1 : (f y).val ≠ 1 := fun h => by
          have e1 := hu_ge2_ne1 _ (f x).isLt hfx1
          have e2 : u[(f y).val]'(f y).isLt = 1 := by simp [u, h]
          omega
        rw [if_neg hfy1]; omega
  have hu_indec : isSumIndecomp u := by
    intro r hr1 hr2
    rw [hulen] at hr2
    by_cases hr1' : r = 1
    · subst hr1'
      refine ⟨⟨0, by omega⟩, by simp only; omega, ?_⟩
      simp only [Fin.getElem_fin, u, List.getElem_cons_zero]; omega
    · obtain ⟨idx, hidx1, hidx2⟩ := hindec (r + a - 1) (by omega) (by omega)
      simp only [Fin.getElem_fin] at hidx2
      by_cases hidx_p : idx.val = p
      · refine ⟨⟨0, by omega⟩, by simp only; omega, ?_⟩
        simp only [Fin.getElem_fin, u, List.getElem_cons_zero]
        have : w[idx.val]'idx.isLt = w[p]'(by omega) := by congr 1
        omega
      · have hidx_gt_a : a < idx.val := by
          by_contra hle; push_neg at hle
          by_cases hidx_q : idx.val = a
          · have : w[idx.val]'idx.isLt = w[a]'(by omega) := by congr 1
            omega
          · have := huniq_gt_a idx.val (by omega) hidx_p; omega
        refine ⟨⟨idx.val - a + 1, by omega⟩, by simp only; omega, ?_⟩
        simp only [Fin.getElem_fin]
        have hvt := hemb_val (idx.val - a + 1) (by omega)
        simp only [embIdx, show idx.val - a + 1 ≠ 0 by omega, show idx.val - a + 1 ≠ 1 by omega, ite_false] at hvt
        have hweq : w[idx.val - a + 1 + a - 1]'(by omega) = w[idx.val]'idx.isLt := by congr 1; omega
        omega
  exact ⟨⟨hu_perm, hu_F, hu_av [3, 2, 1] 3 (by decide) h321,
    hu_av [3, 1, 4, 5, 2] 5 (by decide) hpat⟩, by simp [u], hu_indec⟩

lemma fishburnIndec_31452_decomp {k : ℕ} (hk : 3 ≤ k) {w : List ℕ}
    (hw : w ∈ fishburnIndec k [3, 1, 4, 5, 2]) :
    w = topWord31452 k ∨
      ∃ a ∈ Finset.Ico 3 k, ∃ pos ∈ Finset.Icc 1 (a - 2),
        ∃ u ∈ fishburnIndec (k - a + 1) [3, 1, 4, 5, 2], lift31452 a pos u = w := by
  obtain ⟨⟨hperm, hF, h321, hpat⟩, hw_ne, hindec⟩ := hw
  have hwlen : w.length = k := by rw [hperm.length_eq, List.length_range']
  have hnodup : w.Nodup := hperm.nodup_iff.mpr List.nodup_range'
  have hw_mem : ∀ x ∈ w, 1 ≤ x ∧ x ≤ k := fun x hx => by
    have := hperm.subset hx; rw [List.mem_range'] at this; omega
  obtain ⟨hw0_ge3, hw1_eq1⟩ := fishburn_indec_head_ge3_and_snd_eq1 hk hperm hF h321 hindec
  let a := w[0]'(by omega)
  have ha_ge3 : 3 ≤ a := hw0_ge3
  have ha_le : a ≤ k := (hw_mem _ (List.getElem_mem (by omega : 0 < w.length))).2
  by_cases hak : a = k
  · left
    apply List.ext_getElem
    · rw [hwlen, topWord31452_length (by omega)]
    · intro i hi1 hi2
      rw [topWord31452_getElem (by omega) i (by omega)]
      by_cases hi0 : i = 0
      · subst hi0; simp only [ite_true]; exact hak
      · simp only [hi0, ite_false]
        have hnLRM : ∀ t (ht : t < k), 0 < t → ¬ isLRM w ⟨t, by omega⟩ := by
          intro t ht ht0 h
          have := h ⟨0, by omega⟩ (show (⟨0, by omega⟩ : Fin w.length).val < (⟨t, by omega⟩ : Fin w.length).val by simp only; exact ht0)
          simp only [Fin.getElem_fin] at this
          have := (hw_mem _ (List.getElem_mem (by omega : t < w.length))).2; omega
        have hstrict : ∀ s t (hs : s < k) (ht : t < k), 0 < s → s < t → w[s]'(by omega) < w[t]'(by omega) :=
          fun s t hs ht hs0 hst => nonLRM_strictMono hperm h321 (i := ⟨s, by omega⟩) (j := ⟨t, by omega⟩)
            (by simp only; exact hst) (hnLRM s hs hs0) (hnLRM t ht (by omega))
        have hle1 : ∀ t (ht : t < k), 1 ≤ t → t ≤ w[t]'(by omega) := by
          intro t; induction t with
          | zero => intro _ h; omega
          | succ t ih =>
            intro ht ht1; cases t with
            | zero => rw [hw1_eq1]
            | succ t =>
              have h1 := ih (by omega) (by omega)
              have h2 := hstrict (t + 1) (t + 1 + 1) (by omega) ht (by omega) (by omega)
              omega
        have hle2 : ∀ d, ∀ t (ht : t < k), 1 ≤ t → k - 1 - t = d → w[t]'(by omega) ≤ t := by
          intro d; induction d with
          | zero =>
            intro t ht ht1 hd
            have hne : w[t]'(by omega) ≠ k := fun h => by
              have hw0k : w[0]'(by omega) = k := hak
              have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[t]'(by omega) = w[0]'(by omega) by rw [h, hw0k])
              omega
            have := (hw_mem _ (List.getElem_mem (by omega : t < w.length))).2; omega
          | succ d ih =>
            intro t ht ht1 hd
            have h1 := ih (t + 1) (by omega) (by omega) (by omega)
            have h2 := hstrict t (t + 1) ht (by omega) (by omega) (by omega)
            omega
        have h1 := hle1 i (by omega) (by omega)
        have h2 := hle2 (k - 1 - i) i (by omega) (by omega) rfl
        omega
  · right
    have ha_lt_k : a < k := lt_of_le_of_ne ha_le hak
    have hex_gt_a : ∃ t, t < k ∧ a < w.getD t 0 := by
      have hkin : k ∈ w := hperm.mem_iff.mpr (by rw [List.mem_range']; exact ⟨k - 1, by omega, by omega⟩)
      rw [List.mem_iff_getElem] at hkin
      obtain ⟨t, ht, hwt⟩ := hkin
      exact ⟨t, by omega, by rw [List.getD_eq_getElem _ _ ht, hwt]; exact ha_lt_k⟩
    let p := Nat.find hex_gt_a
    have hp_spec := Nat.find_spec hex_gt_a
    have hp_lt : p < k := hp_spec.1
    have hwp_gt : a < w[p]'(by omega) := by
      have := hp_spec.2; rwa [List.getD_eq_getElem _ _ (by omega : p < w.length)] at this
    have hp_gt1 : 1 < p := by
      by_contra hle; push_neg at hle
      rcases (show p = 0 ∨ p = 1 by omega) with h0 | h1
      · simp only [h0] at hwp_gt; omega
      · simp only [h1] at hwp_gt; omega
    have ham1_in : a - 1 ∈ w := hperm.mem_iff.mpr (by rw [List.mem_range']; exact ⟨a - 2, by omega, by omega⟩)
    rw [List.mem_iff_getElem] at ham1_in
    obtain ⟨q, hq, hwq⟩ := ham1_in
    have hq_pos : 0 < q := by
      by_contra h0; have hq0 : q = 0 := by omega
      have hweq : w[q]'hq = w[0]'(by omega) := by congr 1
      omega
    have hq_nLRM : ¬ isLRM w ⟨q, hq⟩ := by
      intro h; have := h ⟨0, by omega⟩ (show (⟨0, by omega⟩ : Fin w.length).val < (⟨q, hq⟩ : Fin w.length).val by simp only; exact hq_pos)
      simp only [Fin.getElem_fin] at this; omega
    have hp_lt_q : p < q := by
      by_contra hge; push_neg at hge
      have hqp : q < p := lt_of_le_of_ne hge (fun h => by subst h; omega)
      have hbefore_le : ∀ t (ht : t < p), w[t]'(by omega) ≤ a := fun t ht => by
        have hmin := Nat.find_min hex_gt_a ht; push_neg at hmin
        have := hmin (by omega); rwa [List.getD_eq_getElem _ _ (by omega : t < w.length)] at this
      have hall_le_a : ∀ x, 1 ≤ x → x ≤ a → ∃ t, ∃ (_ : t < p), w[t]'(by omega) = x := by
        intro x hx1 hxa
        by_cases hxa' : x = a
        · exact ⟨0, by omega, hxa'.symm⟩
        · by_cases hxm1 : x = a - 1
          · exact ⟨q, hqp, by omega⟩
          · have hxin : x ∈ w := hperm.mem_iff.mpr (by rw [List.mem_range']; exact ⟨x - 1, by omega, by omega⟩)
            rw [List.mem_iff_getElem] at hxin
            obtain ⟨t, ht, hwt⟩ := hxin
            refine ⟨t, ?_, hwt⟩
            by_contra hge'; push_neg at hge'
            have ht_nLRM : ¬ isLRM w ⟨t, ht⟩ := by
              intro h; have := h ⟨0, by omega⟩ (show (⟨0, by omega⟩ : Fin w.length).val < (⟨t, ht⟩ : Fin w.length).val by simp only; omega)
              simp only [Fin.getElem_fin] at this; omega
            have hlt := nonLRM_strictMono hperm h321 (i := ⟨q, hq⟩) (j := ⟨t, ht⟩) (by simp only; omega)
              hq_nLRM ht_nLRM
            simp only [Fin.getElem_fin] at hlt; omega
      have ha_le_p : a ≤ p := by
        have hsub : Finset.Icc 1 a ⊆ (w.take p).toFinset := by
          intro x hx; rw [Finset.mem_Icc] at hx
          obtain ⟨t, ht, hwt⟩ := hall_le_a x hx.1 hx.2
          rw [List.mem_toFinset, List.mem_iff_getElem]
          exact ⟨t, by rw [List.length_take]; omega, by simp [List.getElem_take, hwt]⟩
        have hcard := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hcard
        have hcard2 : (w.take p).toFinset.card ≤ p :=
          le_trans (List.toFinset_card_le _) (List.length_take_le p w)
        omega
      obtain ⟨idx, hidx1, hidx2⟩ := hindec a (by omega) (by omega)
      have := hbefore_le idx.val (by omega)
      simp only [Fin.getElem_fin] at hidx2; omega
    have huniq_gt_a : ∀ t (ht : t < q), t ≠ p → w[t]'(by omega) ≤ a := by
      intro t ht hne
      by_cases htp : t < p
      · have hmin := Nat.find_min hex_gt_a htp; push_neg at hmin
        have := hmin (by omega); rwa [List.getD_eq_getElem _ _ (by omega : t < w.length)] at this
      · have hpt : p < t := by omega
        by_contra hgt; push_neg at hgt
        have hne_val : w[t]'(by omega) ≠ w[p]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
        rcases lt_or_gt_of_ne hne_val with hlt | hgt'
        · apply h321
          rw [occurs_iff_strictMono (by decide : ([3, 2, 1] : List ℕ).Perm (List.range' 1 3))]
          refine ⟨fun idx => match idx.val with
            | 0 => ⟨p, by omega⟩
            | 1 => ⟨t, by omega⟩
            | _ => ⟨q, hq⟩, ?_, ?_⟩
          · intro x y hxy; fin_cases x <;> fin_cases y <;> simp only [Fin.lt_def] at hxy ⊢ <;> omega
          · intro x y hxy; fin_cases x <;> fin_cases y <;>
              simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hxy ⊢ <;> omega
        · apply hpat
          rw [occurs_iff_strictMono (by decide : ([3, 1, 4, 5, 2] : List ℕ).Perm (List.range' 1 5))]
          refine ⟨fun idx => match idx.val with
            | 0 => ⟨0, by omega⟩
            | 1 => ⟨1, by omega⟩
            | 2 => ⟨p, by omega⟩
            | 3 => ⟨t, by omega⟩
            | _ => ⟨q, hq⟩, ?_, ?_⟩
          · intro x y hxy; fin_cases x <;> fin_cases y <;> simp only [Fin.lt_def] at hxy ⊢ <;> omega
          · intro x y hxy; fin_cases x <;> fin_cases y <;>
              simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hxy ⊢ <;> omega
    have hsmall_before_q : ∀ x, 1 ≤ x → x ≤ a - 2 → ∃ t, ∃ (_ : t < q), w[t]'(by omega) = x := by
      intro x hx1 hxa
      have hxin : x ∈ w := hperm.mem_iff.mpr (by rw [List.mem_range']; exact ⟨x - 1, by omega, by omega⟩)
      rw [List.mem_iff_getElem] at hxin
      obtain ⟨t, ht, hwt⟩ := hxin
      refine ⟨t, ?_, hwt⟩
      by_contra hge; push_neg at hge
      have hqt : q < t := lt_of_le_of_ne hge (fun h => by subst h; omega)
      have ht_nLRM : ¬ isLRM w ⟨t, ht⟩ := by
        intro h; have := h ⟨0, by omega⟩ (show (⟨0, by omega⟩ : Fin w.length).val < (⟨t, ht⟩ : Fin w.length).val by simp only; omega)
        simp only [Fin.getElem_fin] at this; omega
      have hlt := nonLRM_strictMono hperm h321 (i := ⟨q, hq⟩) (j := ⟨t, ht⟩) (by simp only; exact hqt)
        hq_nLRM ht_nLRM
      simp only [Fin.getElem_fin] at hlt; omega
    have hq_eq_a : q = a := by
      have hsub1 : insert a (insert (w[p]'(by omega)) (Finset.Icc 1 (a - 1))) ⊆ (w.take (q + 1)).toFinset := by
        intro x hx
        rw [List.mem_toFinset, List.mem_iff_getElem]
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨0, by rw [List.length_take]; omega, by simp [List.getElem_take, a]⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ⟨p, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩
          · rw [Finset.mem_Icc] at hx
            by_cases hxm1 : x = a - 1
            · exact ⟨q, by rw [List.length_take]; omega, by simp [List.getElem_take, hwq, hxm1]⟩
            · obtain ⟨t, ht, hwt⟩ := hsmall_before_q x hx.1 (by omega)
              exact ⟨t, by rw [List.length_take]; omega, by simp [List.getElem_take, hwt]⟩
      have hsub2 : (w.take (q + 1)).toFinset ⊆ insert a (insert (w[p]'(by omega)) (Finset.Icc 1 (a - 1))) := by
        intro x hx
        rw [List.mem_toFinset, List.mem_iff_getElem] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        have htq : t ≤ q := by rw [List.length_take] at ht; omega
        rw [List.getElem_take]
        by_cases ht0 : t = 0
        · subst ht0; exact Finset.mem_insert_self a _
        · by_cases htp : t = p
          · subst htp; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · by_cases htq' : t = q
            · subst htq'; rw [hwq]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩))
            · have hle := huniq_gt_a t (by omega) htp
              have hne : w[t]'(by omega) ≠ a := fun h => by
                have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[t]'(by omega) = w[0]'(by omega) from h); omega
              have hge1 := (hw_mem _ (List.getElem_mem (by omega : t < w.length))).1
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hge1, by omega⟩))
      have heq_fs := Finset.Subset.antisymm hsub2 hsub1
      have hnodup' : (w.take (q + 1)).Nodup := hnodup.sublist (List.take_sublist _ _)
      have hcard := congrArg Finset.card heq_fs
      have hlen_t : (w.take (q + 1)).length = q + 1 := by rw [List.length_take, hwlen, min_eq_left (by omega)]
      rw [List.toFinset_card_of_nodup hnodup', hlen_t] at hcard
      have hnot1 : a ∉ insert (w[p]'(by omega)) (Finset.Icc 1 (a - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : w[p]'(by omega) ∉ Finset.Icc 1 (a - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2, Nat.card_Icc] at hcard
      omega
    let pos := p - 1
    have hpos1 : 1 ≤ pos := by omega
    have hpos2 : pos ≤ a - 2 := by omega
    have hpre_vals : ∀ t (ht : t < a), t ≠ 0 → t ≠ p → w[t]'(by omega) = if t < p then t else t - 1 := by
      have hnLRM_pre : ∀ t (ht : t < a), t ≠ 0 → t ≠ p → ¬ isLRM w ⟨t, by omega⟩ := by
        intro t ht ht0 htp h
        have := h ⟨0, by omega⟩ (show (⟨0, by omega⟩ : Fin w.length).val < (⟨t, by omega⟩ : Fin w.length).val by simp only; omega)
        simp only [Fin.getElem_fin] at this
        have := huniq_gt_a t (by omega) htp; omega
      let idxMap : ℕ → ℕ := fun m => if m < p then m else m + 1
      have hidx_lt : ∀ m, 1 ≤ m → m ≤ a - 2 → idxMap m < a := fun m _ hm => by dsimp [idxMap]; split_ifs <;> omega
      have hidx_ne0 : ∀ m, 1 ≤ m → idxMap m ≠ 0 := fun m hm => by by_cases hmp : m < p <;> simp only [idxMap, hmp, ite_true, ite_false] <;> omega
      have hidx_nep : ∀ m, idxMap m ≠ p := fun m => by dsimp [idxMap]; split_ifs <;> omega
      have hstrict : ∀ m1 m2 (hm1 : 1 ≤ m1) (h12 : m1 < m2) (hm2 : m2 ≤ a - 2),
          w[idxMap m1]'(by have := hidx_lt m1 hm1 (by omega); omega) <
          w[idxMap m2]'(by have := hidx_lt m2 (by omega) hm2; omega) := by
        intro m1 m2 hm1 h12 hm2
        have hlt_idx : idxMap m1 < idxMap m2 := by dsimp [idxMap]; split_ifs <;> omega
        exact nonLRM_strictMono hperm h321
          (i := ⟨idxMap m1, by have := hidx_lt m1 hm1 (by omega); omega⟩)
          (j := ⟨idxMap m2, by have := hidx_lt m2 (by omega) hm2; omega⟩)
          (by simp only; exact hlt_idx)
          (hnLRM_pre _ (hidx_lt m1 hm1 (by omega)) (hidx_ne0 m1 hm1) (hidx_nep m1))
          (hnLRM_pre _ (hidx_lt m2 (by omega) hm2) (hidx_ne0 m2 (by omega)) (hidx_nep m2))
      have hle1 : ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ a - 2),
          m ≤ w[idxMap m]'(by have := hidx_lt m hm1 hm2; omega) := by
        intro m; induction m with
        | zero => intro h; omega
        | succ m ih =>
          intro hm1 hm2; cases m with
          | zero => exact (hw_mem _ (List.getElem_mem (by have hlt := hidx_lt 1 (by omega) (by omega); rw [hwlen]; exact lt_trans hlt ha_lt_k))).1
          | succ m =>
            have h1 := ih (by omega) (by omega)
            have h2 := hstrict (m + 1) (m + 1 + 1) (by omega) (by omega) hm2
            omega
      have hle2 : ∀ d, ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ a - 2), a - 2 - m = d →
          w[idxMap m]'(by have := hidx_lt m hm1 hm2; omega) ≤ m := by
        intro d; induction d with
        | zero =>
          intro m hm1 hm2 hd
          have hlt_q : idxMap m < q := by have := hidx_lt m hm1 hm2; omega
          have hle_a := huniq_gt_a (idxMap m) hlt_q (hidx_nep m)
          have hne_a : w[idxMap m]'(by omega) ≠ a := fun h => by
            have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[idxMap m]'(by omega) = w[0]'(by omega) from h)
            exact hidx_ne0 m hm1 this
          have hne_am1 : w[idxMap m]'(by omega) ≠ a - 1 := fun h => by
            have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[idxMap m]'(by omega) = w[q]'hq by rw [h, hwq])
            omega
          omega
        | succ d ih =>
          intro m hm1 hm2 hd
          have h1 := ih (m + 1) (by omega) (by omega) (by omega)
          have h2 := hstrict m (m + 1) hm1 (by omega) (by omega)
          omega
      intro t ht ht0 htp
      let m := if t < p then t else t - 1
      have hm1 : 1 ≤ m := by dsimp [m]; split_ifs <;> omega
      have hm2 : m ≤ a - 2 := by dsimp [m]; split_ifs <;> omega
      have hidx_eq : idxMap m = t := by dsimp [idxMap, m]; split_ifs <;> omega
      have h1 := hle1 m hm1 hm2
      have h2 := hle2 (a - 2 - m) m hm1 hm2 rfl
      have hweq : w[t]'(by omega) = w[idxMap m]'(by have := hidx_lt m hm1 hm2; omega) := by congr 1; exact hidx_eq.symm
      rw [hweq]; dsimp [m] at h1 h2 ⊢; omega
    have hdrop_gt_a : ∀ j (hj : j < (w.drop (a + 1)).length), a < (w.drop (a + 1))[j]'hj := by
      intro j hj
      rw [List.getElem_drop]
      have hidx : a + 1 + j < w.length := by rw [List.length_drop] at hj; omega
      by_contra hle; push_neg at hle
      have hge1 := (hw_mem _ (List.getElem_mem hidx)).1
      by_cases heq_a : w[a + 1 + j]'hidx = a
      · have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[a + 1 + j]'hidx = w[0]'(by omega) from heq_a); omega
      · by_cases heq_am1 : w[a + 1 + j]'hidx = a - 1
        · have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[a + 1 + j]'hidx = w[q]'hq by rw [heq_am1, hwq]); omega
        · obtain ⟨t, ht, hwt⟩ := hsmall_before_q (w[a + 1 + j]'hidx) hge1 (by omega)
          have := (List.Nodup.getElem_inj_iff hnodup).mp (show w[a + 1 + j]'hidx = w[t]'(by omega) from hwt.symm); omega
    let u := (w[p]'(by omega) - (a - 1)) :: 1 :: (w.drop (a + 1)).map (· - (a - 1))
    have hulen : u.length = k - a + 1 := by simp [u, List.length_drop, hwlen]; omega
    have hlift_u : lift31452 a pos u = w := by
      apply List.ext_getElem
      · rw [lift31452_length ha_ge3 hpos1 hpos2 (by omega), hulen]; omega
      · intro i hi1 hi2
        rw [lift31452_getElem ha_ge3 hpos1 hpos2 (by omega) i (by rw [hulen]; omega)]
        by_cases hi0 : i = 0
        · subst hi0; simp [a]
        · rw [if_neg hi0]
          by_cases hipos : i ≤ pos
          · rw [if_pos hipos]
            have := hpre_vals i (by omega) hi0 (by omega)
            rw [if_pos (by omega)] at this; exact this.symm
          · rw [if_neg hipos]
            by_cases hip1 : i = pos + 1
            · rw [if_pos hip1]
              have : i = p := by omega
              subst this; simp [u]; omega
            · rw [if_neg hip1]
              by_cases hia : i < a
              · rw [if_pos hia]
                have := hpre_vals i hia hi0 (by omega)
                rw [if_neg (by omega)] at this; exact this.symm
              · rw [if_neg hia]
                by_cases hiaeq : i = a
                · rw [if_pos hiaeq]
                  have : i = q := by omega
                  subst this; exact hwq.symm
                · rw [if_neg hiaeq]
                  have hget_u : u[i - a + 1]'(by omega) = w[i]'hi2 - (a - 1) := by
                    have h1 : u[i - a + 1]'(by omega) = u[(i - a - 1) + 2]'(by omega) := by congr 1; omega
                    have h2 : u[(i - a - 1) + 2]'(by omega) = ((w.drop (a + 1)).map (· - (a - 1)))[i - a - 1]'(by simp [List.length_drop, hwlen]; omega) := by
                      simp only [u, List.getElem_cons_succ]
                    rw [h1, h2, List.getElem_map, List.getElem_drop]
                    congr 1; congr 1; omega
                  rw [hget_u]
                  have hgt := hdrop_gt_a (i - a - 1) (by rw [List.length_drop, hwlen]; omega)
                  rw [List.getElem_drop] at hgt
                  have hidx : a + 1 + (i - a - 1) = i := by omega
                  simp only [hidx] at hgt; omega
    have hw_a : w[a]'(by omega) = a - 1 := by
      have : w[a]'(by omega) = w[q]'hq := by congr 1; exact hq_eq_a.symm
      rw [this, hwq]
    have hu_mem_indec := fishburnIndec_31452_unlift_mem ha_ge3 ha_lt_k hp_gt1 (by omega)
      ⟨⟨hperm, hF, h321, hpat⟩, hw_ne, hindec⟩ hwp_gt hw_a
      (fun t ht hne => huniq_gt_a t (by omega) hne) hdrop_gt_a
    exact ⟨a, Finset.mem_Ico.mpr ⟨ha_ge3, ha_lt_k⟩, pos, Finset.mem_Icc.mpr ⟨hpos1, hpos2⟩, u, hu_mem_indec, hlift_u⟩

lemma sum_indecCount_Ico (k : ℕ) (hk : 3 ≤ k) :
    ∑ b ∈ Finset.Ico 2 k, indecCount (k + 1 - b) = 2 ^ (k - 3) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk3 : k < 3
    · have : k = 2 := by omega
      subst this; decide
    · push_neg at hk3
      have hico : Finset.Ico 2 (k + 1) = insert 2 (Finset.Ico 3 (k + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      have hshift : ∑ b ∈ Finset.Ico 3 (k + 1), indecCount (k + 1 + 1 - b) =
          ∑ b ∈ Finset.Ico 2 k, indecCount (k + 1 - b) := by
        apply Finset.sum_bij (fun b _ => b - 1)
        · intro b hb; rw [Finset.mem_Ico] at hb ⊢; omega
        · intro b1 hb1 b2 hb2 h; rw [Finset.mem_Ico] at hb1 hb2; omega
        · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro b hb; rw [Finset.mem_Ico] at hb; congr 1; omega
      rw [hshift, ih hk3]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      simp only [show m + 3 + 1 + 1 - 2 = m + 3 by omega, indecCount,
        show m + 3 - 3 = m by omega, show m + 3 + 1 - 3 = m + 1 by omega]
      ring

lemma sum_31452_arith (k : ℕ) (hk : 3 ≤ k) :
    1 + ∑ a ∈ Finset.Ico 3 k, (a - 2) * indecCount (k - a + 1) = 2 ^ (k - 3) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk3 : k < 3
    · have : k = 2 := by omega
      subst this; simp
    · push_neg at hk3
      have hshift : ∑ a ∈ Finset.Ico 3 (k + 1), (a - 2) * indecCount (k + 1 - a + 1) =
          ∑ b ∈ Finset.Ico 2 k, (b - 1) * indecCount (k + 1 - b) := by
        apply Finset.sum_bij (fun a _ => a - 1)
        · intro a ha; rw [Finset.mem_Ico] at ha ⊢; omega
        · intro a1 ha1 a2 ha2 h; rw [Finset.mem_Ico] at ha1 ha2; omega
        · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro a ha; rw [Finset.mem_Ico] at ha
          have h1 : a - 2 = a - 1 - 1 := by omega
          have h2 : k + 1 - a + 1 = k + 1 - (a - 1) := by omega
          rw [h1, h2]
      rw [hshift]
      have hsplit : Finset.Ico 2 k = insert 2 (Finset.Ico 3 k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hdecomp : ∑ b ∈ Finset.Ico 2 k, (b - 1) * indecCount (k + 1 - b) =
          (∑ b ∈ Finset.Ico 3 k, (b - 2) * indecCount (k - b + 1)) +
          (∑ b ∈ Finset.Ico 2 k, indecCount (k + 1 - b)) := by
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hsum_add : ∑ b ∈ Finset.Ico 3 k, (b - 1) * indecCount (k + 1 - b) =
            (∑ b ∈ Finset.Ico 3 k, (b - 2) * indecCount (k - b + 1)) +
            (∑ b ∈ Finset.Ico 3 k, indecCount (k + 1 - b)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro b hb; rw [Finset.mem_Ico] at hb
          have h1 : k - b + 1 = k + 1 - b := by omega
          have h2 : b - 1 = (b - 2) + 1 := by omega
          rw [h1, h2, add_mul, one_mul]
        rw [hsum_add]; simp only [show (2 : ℕ) - 1 = 1 by omega, one_mul]; omega
      rw [hdecomp]
      have hih := ih hk3
      have h2 := sum_indecCount_Ico k hk3
      have hpow : 2 ^ (k + 1 - 3) = 2 ^ (k - 3) + 2 ^ (k - 3) := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
        simp only [show m + 3 + 1 - 3 = m + 1 by omega, show m + 3 - 3 = m by omega]
        ring
      omega

lemma fishburnIndec_31452_card (k : ℕ) (hk : 1 ≤ k) :
    (fishburnIndec k [3, 1, 4, 5, 2]).ncard = indecCount k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk3 : k < 3
    · interval_cases k
      · exact fishburn_indec_small_1 [3, 1, 4, 5, 2] (by decide)
      · exact fishburn_indec_small_2 [3, 1, 4, 5, 2] (by decide)
    · push_neg at hk3
      let piece : ℕ → Set (List ℕ) := fun a =>
        (fun p : ℕ × List ℕ => lift31452 a p.1 p.2) ''
          ((Finset.Icc 1 (a - 2) : Set ℕ) ×ˢ fishburnIndec (k - a + 1) [3, 1, 4, 5, 2])
      have hunion : fishburnIndec k [3, 1, 4, 5, 2] =
          {topWord31452 k} ∪ ⋃ a ∈ (Finset.Ico 3 k : Set ℕ), piece a := by
        ext w
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_coe,
          piece, Set.mem_image, Set.mem_prod, Prod.exists]
        constructor
        · intro hw
          rcases fishburnIndec_31452_decomp hk3 hw with rfl | ⟨a, ha, pos, hpos, u, hu, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨a, ha, pos, u, ⟨hpos, hu⟩, rfl⟩
        · rintro (rfl | ⟨a, ha, pos, u, ⟨hpos, hu⟩, rfl⟩)
          · exact topWord31452_mem_indec hk3
          · rw [Finset.mem_Ico] at ha; rw [Finset.mem_Icc] at hpos
            exact lift31452_mem_indec ha.1 ha.2 hpos.1 hpos.2 hu
      have hfin_piece : ∀ a ∈ Finset.Ico 3 k, (piece a).Finite := fun a _ =>
        ((Finset.finite_toSet _).prod (fishburnIndec_finite _ _)).image _
      have hdisj_piece : ∀ a1 ∈ Finset.Ico 3 k, ∀ a2 ∈ Finset.Ico 3 k, a1 ≠ a2 →
          Disjoint (piece a1) (piece a2) := by
        intro a1 ha1 a2 ha2 hne
        rw [Set.disjoint_left]
        rintro w ⟨⟨p1, u1⟩, _, rfl⟩ ⟨⟨p2, u2⟩, _, heq⟩
        have h0 := congrArg (fun l => l.headD 0) heq
        simp only [lift31452, List.cons_append, List.headD_cons] at h0
        exact hne h0.symm
      have hdisj_top : Disjoint ({topWord31452 k} : Set (List ℕ)) (⋃ a ∈ (Finset.Ico 3 k : Set ℕ), piece a) := by
        rw [Set.disjoint_left]
        rintro w rfl hw
        simp only [Set.mem_iUnion, Finset.mem_coe, piece, Set.mem_image] at hw
        obtain ⟨a, ha, ⟨p1, u1⟩, _, heq⟩ := hw
        rw [Finset.mem_Ico] at ha
        have h0 := congrArg (fun l => l.headD 0) heq
        simp only [lift31452, topWord31452, List.cons_append, List.headD_cons] at h0
        omega
      have hfin_union : (⋃ a ∈ (Finset.Ico 3 k : Set ℕ), piece a).Finite :=
        finite_biUnion_finset (Finset.Ico 3 k) piece hfin_piece
      rw [hunion, Set.ncard_union_eq hdisj_top (Set.finite_singleton _) hfin_union,
        Set.ncard_singleton, ncard_biUnion_finset (Finset.Ico 3 k) piece hfin_piece hdisj_piece]
      have hsum : ∑ a ∈ Finset.Ico 3 k, (piece a).ncard =
          ∑ a ∈ Finset.Ico 3 k, (a - 2) * indecCount (k - a + 1) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mem_Ico] at ha
        rw [(Set.ncard_image_iff ((Finset.finite_toSet _).prod (fishburnIndec_finite _ _))).mpr
          (lift31452_injOn ha.1 ha.2), Set.ncard_prod, Set.ncard_coe_finset, Nat.card_Icc,
          ih (k - a + 1) (by omega) (by omega)]
        congr 1
      rw [hsum, sum_31452_arith k hk3]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      simp [indecCount]

lemma fishburnAvoiders_31452 (n : ℕ) :
    (fishburnAvoiders n [3, 1, 4, 5, 2]).ncard = pellSeq n := by
  apply fishburnAvoiders_eq_pellSeq_of_indec [3, 1, 4, 5, 2] (m := 5) (by decide) (by omega)
  · intro r hr1 hr2; simp only [List.length_cons, List.length_nil] at hr2
    interval_cases r
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨2, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨3, by decide⟩, by decide, by decide⟩
  · exact fishburnIndec_31452_card

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    dsimp only
    have ha : (fishburnAvoiders (m + 1) [3, 1, 4, 5, 2]).ncard = pellSeq (m + 1) :=
      fishburnAvoiders_31452 (m + 1)
    have hb : (fishburnAvoiders (m + 1) [3, 1, 5, 2, 4]).ncard = pellSeq (m + 1) :=
      fishburnAvoiders_31524 (m + 1)
    have hc : (fishburnAvoiders (m + 1) [4, 1, 5, 2, 3]).ncard = pellSeq (m + 1) :=
      fishburnAvoiders_41523 (m + 1)
    have hq : pellSeq (m + 1) = (pell (m + 1) + pell (m + 1 - 1) + 1) / 2 := rfl
    refine ⟨by rw [ha, hb], by rw [hb, hc], by rw [hc, hq], ?_⟩
    intro pat hpat
    rw [table3_inv_eq_pellSeq (m + 1) pat hpat, ha]
