module

public import NagataHigman.TwoBlock.Seminormal

@[expose] public section
noncomputable section
namespace NagataHigman.Seminormal
open NagataHigman.Proofs Equiv Matrix
open scoped Classical

variable {N : ℕ} {lam : Shape N}

def tableauFintype (lam : Shape N) : Fintype (SYT lam) :=
  Fintype.ofInjective (fun T : SYT lam => fun k : Fin N =>
    (⟨T.pos k, T.pos_mem k⟩ : ↥lam.diagram.cells)) (by
      intro T U e
      apply key_injective
      funext k
      have he : T.pos k = U.pos k := congrArg Subtype.val (congrFun e k)
      simp [key, SYT.content, he])

theorem missing_sign (T : SYT lam) (i j : Fin N) (h : j.val = i.val + 1)
    (hm : ¬ ∃ U : SYT lam, key U = key T ∘ swap i j) :
    diagonal T i j = 1 ∨ diagonal T i j = -1 := by
  have hc : (T.pos i).1 ≤ (T.pos j).1 ∧ (T.pos i).2 ≤ (T.pos j).2 := by
    by_contra hn
    exact hm (swapped_exists T i j h hn).exists
  obtain ⟨hr,hc'⟩ := hc
  have mid (x y : ℕ) (hx : (T.pos i).1 ≤ x) (hy : (T.pos i).2 ≤ y)
      (hx' : x ≤ (T.pos j).1) (hy' : y ≤ (T.pos j).2) :
      T.pos i = (x,y) ∨ T.pos j = (x,y) := by
    obtain ⟨k,hk,hkj⟩ := exists_le_of_le T (k := j) (c := (x,y)) hx' hy'
    have hik := T.pos_mono i k (by rw [hk]; exact hx) (by rw [hk]; exact hy)
    rcases (show k = i ∨ k = j by omega) with e | e <;> subst k <;> tauto
  have gap : T.content j - T.content i = 1 ∨ T.content j - T.content i = -1 := by
    unfold SYT.content
    by_cases e : (T.pos i).1 < (T.pos j).1
    · have a := mid ((T.pos i).1 + 1) (T.pos i).2 (by omega) le_rfl e hc'
      simp only [Prod.ext_iff] at a
      omega
    · have b : (T.pos i).2 < (T.pos j).2 := by
        by_contra hn
        have := Fin.le_def.mp (T.pos_mono j i (by omega) (by omega))
        omega
      have a := mid (T.pos i).1 ((T.pos i).2 + 1) le_rfl (by omega) hr b
      simp only [Prod.ext_iff] at a
      omega
  unfold diagonal
  rw [← Int.cast_sub]
  rcases gap with g | g <;> rw [g] <;> norm_num

theorem reverse_gap (T U : SYT lam) (i j : Fin N)
    (hu : key U = key T ∘ swap i j) : diagonal U i j = -diagonal T i j := by
  have a : U.content i = T.content j := by simpa [key] using congrFun hu i
  have b : U.content j = T.content i := by simpa [key] using congrFun hu j
  unfold diagonal
  rw [a,b,← neg_sub (T.content j : ℚ) (T.content i : ℚ), div_neg]

variable [Fintype (SYT lam)]

theorem column_mul (A : Matrix (SYT lam) (SYT lam) ℚ) (R T U : SYT lam)
    (i j : Fin N) (h : j.val = i.val + 1) (hu : key U = key T ∘ swap i j) :
    (A * swapMatrix lam i j) R T =
      A R T * diagonal T i j + A R U * (1 - diagonal T i j) := by
  have ne : T ≠ U := by
    intro e
    subst U
    exact adjacent_content_ne T i j h (by simpa [key] using (congrFun hu i).symm)
  have col (V : SYT lam) : swapMatrix lam i j V T =
      (if V = T then diagonal T i j else 0) +
      (if V = U then 1 - diagonal T i j else 0) := by
    by_cases hv : V = T
    · subst V
      simp [ne, diagonal_entry]
    · simp [swapMatrix,hv,← hu,(key_injective (lam := lam)).eq_iff]
  rw [Matrix.mul_apply]
  simp_rw [col, mul_add]
  rw [Finset.sum_add_distrib]
  simp [mul_ite]

theorem swap_square (lam : Shape N) [Fintype (SYT lam)] (i j : Fin N)
    (h : j.val = i.val + 1) :
    swapMatrix lam i j * swapMatrix lam i j = 1 := by
  ext R T
  by_cases hm : ∃ U : SYT lam, key U = key T ∘ swap i j
  · obtain ⟨U,hu⟩ := hm
    have rev : key U ∘ swap i j = key T := by
      funext k
      simp [hu]
    have ne : T ≠ U := by
      intro e
      subst U
      exact adjacent_content_ne T i j h (by simpa [key] using (congrFun hu i).symm)
    rw [column_mul _ R T U i j h hu, Matrix.one_apply]
    have dg := reverse_gap T U i j hu
    by_cases rt : R = T
    · subst R
      simp [swapMatrix,ne,rev,dg] <;> ring
    by_cases ru : R = U
    · subst R
      simp [swapMatrix,rt,hu,dg] <;> ring
    simp [swapMatrix,rt,ru,rev,← hu,(key_injective (lam := lam)).eq_iff]
  · rw [Matrix.mul_apply, Matrix.one_apply]
    have step : (∑ k, swapMatrix lam i j R k * swapMatrix lam i j k T) =
        swapMatrix lam i j R T * diagonal T i j := by
      rw [Finset.sum_eq_single_of_mem T (Finset.mem_univ _)]
      · rw [diagonal_entry]
      · intro U _ ne
        rw [missing_column T i j hm U, if_neg ne, mul_zero]
    rw [step, missing_column T i j hm R]
    rcases missing_sign T i j h hm with g | g <;>
      by_cases rt : R = T <;> simp [rt,g]

def contentMatrix (lam : Shape N) (k : Fin N) : Matrix (SYT lam) (SYT lam) ℚ :=
  Matrix.diagonal (fun T : SYT lam => (T.content k : ℚ))

theorem content_initial (lam : Shape N) (i : Fin N) (hi : i.val = 0) :
    contentMatrix lam i = 0 := by
  have hz (T : SYT lam) : T.content i = 0 := by
    obtain ⟨k,hk,hki⟩ := exists_le_of_le T (k := i) (c := (0,0))
      (Nat.zero_le _) (Nat.zero_le _)
    have e : k = i := by omega
    subst k
    simp [SYT.content,hk]
  ext R T
  simp [contentMatrix, Matrix.diagonal_apply, hz]

theorem content_step (lam : Shape N) [Fintype (SYT lam)] (i j : Fin N)
    (h : j.val = i.val + 1) :
    contentMatrix lam j * swapMatrix lam i j =
      swapMatrix lam i j * contentMatrix lam i + 1 := by
  ext R T
  rw [Matrix.add_apply, Matrix.one_apply, contentMatrix, contentMatrix,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases e : R = T
  · subst R
    rw [diagonal_entry, if_pos rfl]
    linarith [diagonal_spec T i j h]
  rw [if_neg e, add_zero]
  by_cases hu : key R = key T ∘ swap i j
  · have a : R.content j = T.content i := by simpa [key] using congrFun hu j
    rw [a,mul_comm]
  simp [swapMatrix,e,hu]

theorem jm_recursion (lam : Shape N) [Fintype (SYT lam)] (i j : Fin N)
    (h : j.val = i.val + 1) :
    contentMatrix lam j =
      swapMatrix lam i j * contentMatrix lam i * swapMatrix lam i j +
      swapMatrix lam i j := by
  have eq := congrArg (fun A => A * swapMatrix lam i j) (content_step lam i j h)
  change contentMatrix lam j * swapMatrix lam i j * swapMatrix lam i j =
    (swapMatrix lam i j * contentMatrix lam i + 1) * swapMatrix lam i j at eq
  rw [mul_assoc, swap_square lam i j h, mul_one, add_mul, one_mul] at eq
  exact eq

end NagataHigman.Seminormal
