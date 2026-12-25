module

public import NagataHigman.TwoBlock.Support
public import NagataHigman.TwoBlock.RationalSystem
public import NagataHigman.Proofs.PropExact

@[expose] public section
noncomputable section
namespace NagataHigman.TwoBlock
open NagataHigman.Proofs Equiv Finset Matrix

theorem cycle_vanishing (n : ℕ) (hn : 3 ≤ n) (Y : YoungSystem ℚ (n^2 - 2)) :
    cycleSpan ℚ (n^2 - 2) ⊓ Y.boxSum n = ⊥ := by
  have hN : 2 < n^2 - 2 := by
    have : 9 ≤ n^2 := by nlinarith
    omega
  let l := deletedShape n hn .horizontal
  let m := deletedShape n hn .vertical
  have ca : Corner Y l 1 := by
    simpa only [scalar, Int.cast_one] using
      corner_of_deleted Y l n hn .horizontal (deletedShape_spec n hn .horizontal) (by omega)
  have cb : Corner Y m (-1) := by
    simpa only [scalar, Int.cast_neg, Int.cast_one] using
      corner_of_deleted Y m n hn .vertical (deletedShape_spec n hn .vertical) (by omega)
  apply eq_bot_iff.mpr
  intro f hf
  obtain ⟨hcy,hbox⟩ := Submodule.mem_inf.mp hf
  have hs : f ∈ Y.blockSum {μ | μ = l ∨ μ = m} := by
    apply (YoungSystem.mem_blockSum_iff Y).2
    intro μ hμ
    exact (YoungSystem.mem_blockSum_iff Y).1 hbox μ
      (fun h => hμ (box_cases n hn μ h))
  obtain ⟨a,b,ha,hb,rfl⟩ := split_two_blocks Y l m f hs
  have he := two_block_energy ca cb ha hb hcy
  have hz : Z ℚ (n^2 - 2) * (a+b) = a-b := by
    rw [mul_add, ca.act ha, cb.act hb, one_smul, neg_smul, one_smul, sub_eq_add_neg]
  have hg : a-b = 0 := by
    refine zero_of_energy (a-b) ?_ he
    rw [← hz]
    exact fixed_support hN _ hcy
  have hh := congrArg (fun x => Z ℚ (n^2 - 2) * x) hg
  change Z ℚ (n^2 - 2) * (a-b) = Z ℚ (n^2 - 2) * 0 at hh
  rw [mul_sub, ca.act ha, cb.act hb, one_smul, neg_smul, one_smul, sub_neg_eq_add,
    mul_zero] at hh
  exact (Submodule.mem_bot ℚ).2 hh

end NagataHigman.TwoBlock

namespace NagataHigman
open Proofs

variable (F : Type*) [Field F] [CharZero F]

/-- The multilinear identity, transported from rational coefficients. -/
theorem firstLettersProd_square_sub_three (n : ℕ) (hn : 3 ≤ n) :
    firstLettersProd F (n^2 - 3) ∈ TIdeal F n := by
  have hs : 9 ≤ n^2 := by nlinarith
  apply mem_TIdeal_transfer n (n^2 - 3) (by omega) ℚ F
  let Y := Seminormal.rationalSystem (n^2 - 2)
  have hd : n^2 - 3 + 1 = n^2 - 2 := by omega
  have close (k : ℕ) (hk : k = n^2 - 2) :
      ∃ W : YoungSystem ℚ k, cycleSpan ℚ k ⊓ W.boxSum n = ⊥ := by
    subst k
    exact ⟨Y, TwoBlock.cycle_vanishing n hn Y⟩
  obtain ⟨W,hW⟩ := close _ hd
  exact (prop_2_1_iff_general n (n^2 - 3) (by omega) (by omega) W).mpr hW

theorem nhIndex_le_square_sub_three (n : ℕ) (hn : 3 ≤ n) :
    nhIndex F n ≤ n^2 - 3 := by
  have hs : 9 ≤ n^2 := by nlinarith
  exact Nat.sInf_le (show n^2 - 3 ∈ {m | 1 ≤ m ∧ firstLettersProd F m ∈ TIdeal F n}
    from ⟨by omega, firstLettersProd_square_sub_three F n hn⟩)

/-- Algebra form of the bound, including algebras without a unit. -/
theorem product_zero_square_sub_three (n : ℕ) (hn : 3 ≤ n)
    {R : Type*} [NonUnitalRing R] [Module F R]
    [IsScalarTower F R R] [SMulCommClass F R R]
    (hnil : ∀ x : R, nuPow x n = 0) (xs : Fin (n^2 - 3) → R) :
    tupleProd (n^2 - 3) xs = 0 := by
  have hs : 9 ≤ n^2 := by nlinarith
  exact tupleProd_eq_zero_of_mem (by omega : 1 ≤ n^2 - 3)
    (firstLettersProd_square_sub_three F n hn) hnil xs

theorem nhIndex_six_le_33 : nhIndex F 6 ≤ 33 :=
  nhIndex_le_square_sub_three F 6 (by norm_num)

end NagataHigman
