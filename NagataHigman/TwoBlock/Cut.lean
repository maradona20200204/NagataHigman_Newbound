module

public import NagataHigman.TwoBlock.Shapes

@[expose] public section
noncomputable section
namespace NagataHigman.TwoBlock
open NagataHigman.Proofs Equiv Finset Matrix

variable {N : ℕ}
variable {F : Type*} [Field F]

theorem perm_mul_coeff (s t : Perm (Fin N)) (f : GrpAlg F N) :
    (perm F s * f).coeff t = f.coeff (s⁻¹ * t) := by
  classical
  conv_lhs => rw [← sum_coeff_smul_perm f]
  simp only [Finset.mul_sum, mul_smul_comm, perm_mul_perm,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, coeff_perm]
  rw [Finset.sum_eq_single (s⁻¹ * t)]
  · simp
  · intro p _ hp
    have he : s * p ≠ t := by
      intro h
      apply hp
      calc p = s⁻¹ * (s * p) := by group
        _ = s⁻¹ * t := by rw [h]
    simp [he]
  · simp

theorem mul_perm_coeff (s t : Perm (Fin N)) (f : GrpAlg F N) :
    (f * perm F s).coeff t = f.coeff (t * s⁻¹) := by
  classical
  conv_lhs => rw [← sum_coeff_smul_perm f]
  simp only [Finset.sum_mul, smul_mul_assoc, perm_mul_perm,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, coeff_perm]
  rw [Finset.sum_eq_single (t * s⁻¹)]
  · simp
  · intro p _ hp
    have he : p * s ≠ t := by
      intro h
      apply hp
      calc p = (p * s) * s⁻¹ := by group
        _ = t * s⁻¹ := by rw [h]
    simp [he]
  · simp

abbrev G (N : ℕ) := GrpAlg ℚ N
abbrev P (N : ℕ) := Perm (Fin N)

def cut (j : Fin N) : G N →ₗ[ℚ] G N where
  toFun f := ∑ p : P N, (if p j = j then f.coeff p else 0) • perm ℚ p
  map_add' a b := by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro p
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum_smul_perm]
    split <;> simp
  map_smul' c a := by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro p
    simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_sum_smul_perm,
      RingHom.id_apply]
    split <;> simp

@[simp] theorem cut_coeff (j : Fin N) (f : G N) (p : P N) :
    (cut j f).coeff p = if p j = j then f.coeff p else 0 :=
  coeff_sum_smul_perm _ p

theorem cut_left (j : Fin N) (p : P N) (hp : p j = j) (f : G N) :
    cut j (perm ℚ p * f) = perm ℚ p * cut j f := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro q
  rw [cut_coeff, perm_mul_coeff, perm_mul_coeff, cut_coeff, Perm.mul_apply]
  simp only [Perm.inv_eq_iff_eq, hp]

theorem cut_right (j : Fin N) (p : P N) (hp : p j = j) (f : G N) :
    cut j (f * perm ℚ p) = cut j f * perm ℚ p := by
  have he : p⁻¹ j = j := by rw [Perm.inv_eq_iff_eq, hp]
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro q
  rw [cut_coeff, mul_perm_coeff, mul_perm_coeff, cut_coeff, Perm.mul_apply, he]

def τ (j k : Fin N) : G N := perm ℚ (swap k j)

theorem cosets (j : Fin N) (f : G N) :
    ∑ k, τ j k * cut j (τ j k * f) = f := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro p
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, τ, perm_mul_coeff,
    cut_coeff, Perm.mul_apply, Perm.inv_eq_iff_eq, swap_apply_right, ← mul_assoc,
    ← _root_.mul_inv_rev, Equiv.swap_mul_self, inv_one, one_mul]
  simp

abbrev X (j : Fin N) := starElem ℚ j
abbrev S (j : Fin N) := Z ℚ N - X j

theorem X_stab (j : Fin N) (p : P N) (hp : p j = j) :
    perm ℚ p * X j = X j * perm ℚ p := by
  have h := perm_conj_starElem ℚ p j
  rw [hp] at h
  have h' := congrArg (fun x : G N => x * perm ℚ p) h
  simpa only [mul_assoc, perm_mul_perm, inv_mul_cancel, NagataHigman.Proofs.perm_one, mul_one] using h'

theorem cut_comm (j : Fin N) (f : G N) : cut j f * X j = X j * cut j f := by
  change (∑ p : P N, (if p j = j then f.coeff p else 0) • perm ℚ p) * X j =
    X j * ∑ p : P N, (if p j = j then f.coeff p else 0) • perm ℚ p
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p j = j
  · rw [smul_mul_assoc, mul_smul_comm, X_stab j p hp]
  · simp [hp]

private theorem S_sum (j : Fin N) :
    S j = ∑ k : Fin N, ∑ i : Fin N,
      if i < k ∧ i ≠ j ∧ k ≠ j then perm ℚ (swap i k) else 0 := by
  let q (i k : Fin N) := perm ℚ (swap i k)
  have h (i k : Fin N) :
      (if i < k then q i k else 0) =
        (if i < k ∧ i ≠ j ∧ k ≠ j then q i k else 0) +
        (if k = j then (if i < j then q i j else 0) else 0) +
        (if i = j then (if j < k then q k j else 0) else 0) := by
    by_cases hi : i = j
    · subst i
      by_cases hk : k = j <;> simp [hk, q, Equiv.swap_comm]
    · by_cases hk : k = j <;> simp [hi, hk]
  have hx (i : Fin N) :
      (if i ≠ j then q i j else 0) =
        (if i < j then q i j else 0) + (if j < i then q i j else 0) := by
    rcases lt_trichotomy i j with hh|hh|hh
    · simp [hh, ne_of_lt hh, not_lt_of_ge hh.le]
    · simp [hh]
    · simp [hh, ne_of_gt hh, not_lt_of_ge hh.le]
  apply sub_eq_iff_eq_add.mpr
  simp only [Z, jucysMurphy, X, starElem, Finset.sum_filter]
  change (∑ k : Fin N, ∑ i : Fin N, if i < k then q i k else 0) =
    _ + ∑ i : Fin N, if i ≠ j then q i j else 0
  conv_lhs =>
    arg 2; ext k; arg 2; ext i; rw [h i k]
  simp_rw [hx]
  have mid :
      (∑ k : Fin N, ∑ i : Fin N, if k = j then (if i < j then q i j else 0) else 0) =
        ∑ i : Fin N, if i < j then q i j else 0 := by
    rw [Finset.sum_comm]
    simp
  simp only [Finset.sum_add_distrib]
  rw [mid]
  simp [add_assoc, q]

theorem cut_S (j : Fin N) (f : G N) :
    cut j (S j * f) = S j * cut j f ∧ cut j (f * S j) = cut j f * S j := by
  rw [S_sum]
  constructor <;> simp only [Finset.sum_mul, Finset.mul_sum, map_sum] <;>
    apply Finset.sum_congr rfl <;> intro k _ <;> apply Finset.sum_congr rfl <;> intro i _
  all_goals
    split
    · rename_i h
      have hf : swap i k j = j := by
        rw [Equiv.swap_apply_def, ite_eq_right (Ne.symm h.2.1), ite_eq_right (Ne.symm h.2.2)]
      first | exact cut_left j _ hf f | exact cut_right j _ hf f
    · simp

end NagataHigman.TwoBlock
