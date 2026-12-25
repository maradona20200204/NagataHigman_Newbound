module

public import NagataHigman.TwoBlock.Generators

@[expose] public section
noncomputable section
namespace NagataHigman.Seminormal
open NagataHigman.Proofs Equiv Matrix
open scoped Classical
variable {N : ℕ} {lam : Shape N}

theorem key_to_pos (T U : SYT lam) (i j : Fin N) (h : j.val = i.val + 1)
    (hu : key U = key T ∘ swap i j) : U.pos = T.pos ∘ swap i j := by
  have hc (k : Fin N) : U.content k = T.content (swap i j k) := congrFun hu k
  have ord (a b : Fin N) (e : U.content a = U.content b) (lt : a < b) :
      swap i j a < swap i j b := by
    rw [hc,hc] at e
    by_cases ai : a = i
    · subst a
      have bj : b ≠ j := by
        intro eq
        subst b
        simp only [swap_apply_left,swap_apply_right] at e
        exact adjacent_content_ne T i j h e
      rw [swap_apply_left,swap_apply_of_ne_of_ne (ne_of_gt lt) bj]
      omega
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  funext k
  change U.pos k = T.pos (swap i j k)
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    have eq := hc k
    unfold SYT.content at eq
    rcases lt_trichotomy (U.pos k).1 (T.pos (swap i j k)).1 with l | l | l
    · obtain ⟨m,hm,hmk⟩ := exists_le_of_le T (k := swap i j k) (c := U.pos k) l.le (by omega)
      have lt : m < swap i j k := lt_of_le_of_ne hmk (by intro e; subst m; rw [hm] at l; omega)
      let r := swap i j m
      have sr : swap i j r = m := by simp [r]
      have er : U.content k = U.content r := by rw [hc r,sr]; simp [SYT.content,hm]
      have rk : r < k := by
        by_contra hn
        rcases (le_of_not_gt hn).eq_or_lt with e | e
        · rw [e,sr] at lt; omega
        · have := ord k r er e
          rw [sr] at this
          omega
      have a := ih r rk
      rw [sr,hm] at a
      exact (ne_of_lt rk (U.pos_injective a)).elim
    · exact Prod.ext l (by omega)
    · obtain ⟨m,hm,hmk⟩ := exists_le_of_le U (k := k) (c := T.pos (swap i j k)) l.le (by omega)
      have lt : m < k := lt_of_le_of_ne hmk (by intro e; subst m; rw [hm] at l; omega)
      have a := (ih m lt).symm.trans hm
      exact (ne_of_lt lt ((swap i j).injective (T.pos_injective a))).elim


private theorem transport (T U : SYT lam) (i j k l : Fin N)
    (h : j.val = i.val + 1) (p : U.pos = T.pos ∘ swap k l)
    (a : i ≠ k) (b : i ≠ l) (c : j ≠ k) (d : j ≠ l) :
    diagonal U i j = diagonal T i j ∧
    ((∃ V : SYT lam, key V = key U ∘ swap i j) ↔
     (∃ V : SYT lam, key V = key T ∘ swap i j)) := by
  have pi : U.pos i = T.pos i := by rw [p,Function.comp_apply,swap_apply_of_ne_of_ne a b]
  have pj : U.pos j = T.pos j := by rw [p,Function.comp_apply,swap_apply_of_ne_of_ne c d]
  have test (A : SYT lam) :
      (∃ V : SYT lam, key V = key A ∘ swap i j) ↔
      ¬ ((A.pos i).1 ≤ (A.pos j).1 ∧ (A.pos i).2 ≤ (A.pos j).2) := by
    constructor
    · rintro ⟨V,hv⟩ ⟨x,y⟩
      have q := key_to_pos A V i j h hv
      have t : j ≤ i := V.pos_mono j i (by simpa [q] using x) (by simpa [q] using y)
      omega
    · exact fun e => (swapped_exists A i j h e).exists
  rw [test U,test T]
  simp [diagonal,SYT.content,pi,pj]

variable [Fintype (SYT lam)]

private theorem col_zero (A : Matrix (SYT lam) (SYT lam) ℚ) (R T : SYT lam)
    (i j : Fin N) (hm : ¬ ∃ U : SYT lam, key U = key T ∘ swap i j) :
    (A * swapMatrix lam i j) R T = A R T * diagonal T i j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single_of_mem T (Finset.mem_univ _)]
  · rw [diagonal_entry]
  · intro U _ ne
    rw [missing_column T i j hm U, if_neg ne, mul_zero]

private theorem col_two (R T U : SYT lam) (i j : Fin N) (h : j.val = i.val + 1)
    (hu : key U = key T ∘ swap i j) :
    swapMatrix lam i j R T = (if R = T then diagonal T i j else 0) +
      (if R = U then 1 - diagonal T i j else 0) :=
  swapped_column T U i j h (key_to_pos T U i j h hu) R

theorem distant (lam : Shape N) [Fintype (SYT lam)] (i j k l : Fin N)
    (h : j.val = i.val + 1) (g : l.val = k.val + 1) (sep : j < k) :
    swapMatrix lam i j * swapMatrix lam k l =
      swapMatrix lam k l * swapMatrix lam i j := by
  have a : i ≠ k := by omega
  have b : i ≠ l := by omega
  have c : j ≠ k := by omega
  have d : j ≠ l := by omega
  ext R T
  by_cases x : ∃ U : SYT lam, key U = key T ∘ swap i j
  · obtain ⟨U,hu⟩ := x
    obtain ⟨du,eu⟩ := transport T U k l i j g (key_to_pos T U i j h hu)
      (Ne.symm a) (Ne.symm c) (Ne.symm b) (Ne.symm d)
    rw [column_mul _ R T U i j h hu]
    by_cases y : ∃ V : SYT lam, key V = key T ∘ swap k l
    · obtain ⟨V,hv⟩ := y
      obtain ⟨dv,ev⟩ := transport T V i j k l h (key_to_pos T V k l g hv) a b c d
      obtain ⟨W,hw⟩ := eu.mpr ⟨V,hv⟩
      have hw' : key W = key V ∘ swap i j := by
        rw [hw,hu,hv]
        funext z
        by_cases zi : z = i
        · subst z
          simp [swap_apply_of_ne_of_ne a b,swap_apply_of_ne_of_ne c d]
        by_cases zj : z = j
        · subst z
          simp [swap_apply_of_ne_of_ne a b,swap_apply_of_ne_of_ne c d]
        by_cases zk : z = k
        · subst z
          simp [swap_apply_of_ne_of_ne (Ne.symm a) (Ne.symm c),
            swap_apply_of_ne_of_ne (Ne.symm b) (Ne.symm d)]
        by_cases zl : z = l
        · subst z
          simp [swap_apply_of_ne_of_ne (Ne.symm a) (Ne.symm c),
            swap_apply_of_ne_of_ne (Ne.symm b) (Ne.symm d)]
        simp [swap_apply_of_ne_of_ne zi zj, swap_apply_of_ne_of_ne zk zl]
      rw [column_mul _ R T V k l g hv, col_two R T U i j h hu,
        col_two R V W i j h hw',col_two R T V k l g hv,
        col_two R U W k l g hw,dv,du]
      split_ifs <;> ring
    · rw [col_zero _ R T k l y, col_two R T U i j h hu,
        missing_column T k l y R,missing_column U k l (mt eu.mp y) R,du]
      split_ifs <;> ring
  · rw [col_zero _ R T i j x]
    by_cases y : ∃ V : SYT lam, key V = key T ∘ swap k l
    · obtain ⟨V,hv⟩ := y
      obtain ⟨dv,ev⟩ := transport T V i j k l h (key_to_pos T V k l g hv) a b c d
      rw [column_mul _ R T V k l g hv,col_two R T V k l g hv,
        missing_column T i j x R,missing_column V i j (mt ev.mp x) R,dv]
      split_ifs <;> ring
    · rw [col_zero _ R T k l y,missing_column T i j x R,missing_column T k l y R]
      split_ifs <;> ring

end NagataHigman.Seminormal
