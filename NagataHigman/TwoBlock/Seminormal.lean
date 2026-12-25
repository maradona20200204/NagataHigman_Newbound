module

public import NagataHigman.Proofs.ContentGap
public import NagataHigman.Proofs.SytConnect

@[expose] public section
noncomputable section

namespace NagataHigman.Seminormal
open NagataHigman.Proofs Equiv
open scoped Classical

variable {N : ℕ} {lam : Shape N}

/-- The content tuple used as a key by Specht.swap in the supplied source. -/
def key (T : SYT lam) : Fin N → ℤ := T.content

theorem key_injective : Function.Injective (key (lam := lam)) := by
  intro T T' h
  exact syt_eq_of_content_eq (fun i => congrFun h i)

theorem adjacent_content_ne (T : SYT lam) (i j : Fin N) (h : j.val = i.val + 1) :
    T.content j ≠ T.content i := by
  intro he
  unfold SYT.content at he
  have h₁ := not_southeast_of_succ T i j h
  have h₂ : ¬ ((T.pos j).1 ≤ (T.pos i).1 ∧ (T.pos j).2 ≤ (T.pos i).2) := by
    rintro ⟨hr,hc⟩
    have := Fin.le_def.mp (T.pos_mono j i hr hc)
    omega
  exact h₁ (by omega) (by omega)

def diagonal (T : SYT lam) (i j : Fin N) : ℚ :=
  1 / ((T.content j : ℚ) - (T.content i : ℚ))

theorem diagonal_spec (T : SYT lam) (i j : Fin N) (h : j.val = i.val + 1) :
    diagonal T i j * ((T.content j : ℚ) - (T.content i : ℚ)) = 1 := by
  have hn : (T.content j : ℚ) ≠ (T.content i : ℚ) := by
    exact_mod_cast adjacent_content_ne T i j h
  exact div_mul_cancel₀ 1 (sub_ne_zero.mpr hn)

/-- The rational matrix in the manuscript, indexed by standard tableaux.
The column belongs to T. A missing swapped key contributes no entry. -/
def swapMatrix (lam : Shape N) (i j : Fin N) : Matrix (SYT lam) (SYT lam) ℚ :=
  fun R T => if R = T then diagonal T i j
    else if key R = key T ∘ swap i j then 1 - diagonal T i j else 0

theorem diagonal_entry (T : SYT lam) (i j : Fin N) :
    swapMatrix lam i j T T = diagonal T i j := by simp [swapMatrix]

theorem swapped_key (T U : SYT lam) (i j : Fin N)
    (hu : U.pos = T.pos ∘ swap i j) : key U = key T ∘ swap i j := by
  funext k
  simp [key, SYT.content, hu]

theorem swapped_column (T U : SYT lam) (i j : Fin N) (h : j.val = i.val + 1)
    (hu : U.pos = T.pos ∘ swap i j) (R : SYT lam) :
    swapMatrix lam i j R T =
      (if R = T then diagonal T i j else 0) +
      (if R = U then 1 - diagonal T i j else 0) := by
  have hne : T ≠ U := by
    intro e
    subst U
    have hpos : T.pos i = T.pos j := by
      simpa using congrFun hu i
    have he := congrArg Fin.val (T.pos_injective hpos)
    omega
  have hk := swapped_key T U i j hu
  by_cases hr : R = T
  · subst R
    simp [swapMatrix,hne]
  · simp [swapMatrix,hr,← hk,key_injective.eq_iff]

theorem swapped_exists (T : SYT lam) (i j : Fin N) (h : j.val = i.val + 1)
    (hi : ¬ ((T.pos i).1 ≤ (T.pos j).1 ∧ (T.pos i).2 ≤ (T.pos j).2)) :
    ∃! U : SYT lam, key U = key T ∘ swap i j := by
  have hs := swapped_key T _ i j (swapSYT_pos T i j h hi)
  exact ⟨swapSYT T i j h hi, hs, fun _ he => key_injective (he.trans hs.symm)⟩

theorem missing_column (T : SYT lam) (i j : Fin N)
    (h : ¬ ∃ U : SYT lam, key U = key T ∘ swap i j) (R : SYT lam) :
    swapMatrix lam i j R T = if R = T then diagonal T i j else 0 := by
  have hr : key R ≠ key T ∘ swap i j := fun e => h ⟨R,e⟩
  simp [swapMatrix,hr]

end NagataHigman.Seminormal
