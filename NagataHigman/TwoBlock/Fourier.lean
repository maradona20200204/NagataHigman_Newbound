module

public import NagataHigman.TwoBlock.Wedderburn

@[expose] public section
noncomputable section
namespace NagataHigman.Seminormal
open NagataHigman.Proofs Equiv Finset Matrix
open scoped Classical

variable {N : ℕ}

private theorem translated (c : Shape N → ℚ)
    (hc : ∀ a : GrpAlg ℚ N, a.coeff 1 = ∑ μ, c μ * trace (blockMap μ a))
    (a : GrpAlg ℚ N) (p : Perm (Fin N)) :
    a.coeff p = ∑ μ, c μ * trace (rho μ p⁻¹ * blockMap μ a) := by
  have h := hc (perm ℚ p⁻¹ * a)
  simpa only [TwoBlock.perm_mul_coeff,inv_inv,mul_one,map_mul,block_perm] using h

/-- Evaluate the coefficient of a lifted matrix unit in its own block. -/
private theorem unit_sum (c : Shape N → ℚ)
    (hc : ∀ a : GrpAlg ℚ N, a.coeff 1 = ∑ μ, c μ * trace (blockMap μ a))
    (μ : Shape N) (i j : Fin (degree μ)) :
    (1 : ℚ) = ∑ p : Perm (Fin N), c μ * (rho μ p i j * rho μ p⁻¹ j i) := by
  obtain ⟨a,ha,hz⟩ := matrix_unit μ i j
  have coeff (p : Perm (Fin N)) : a.coeff p = c μ * rho μ p⁻¹ j i := by
    rw [translated c hc a p,Finset.sum_eq_single_of_mem μ (mem_univ _)]
    · rw [ha,Matrix.trace_mul_comm,Matrix.trace_single_mul,one_smul]
    intro ν _ ne
    rw [hz ν ne,mul_zero,Matrix.trace_zero,mul_zero]
  have exp : blockMap μ a = ∑ p, a.coeff p • rho μ p := by
    conv_lhs => rw [← sum_coeff_smul_perm a]
    simp only [map_sum,map_smul,block_perm]
  calc
    (1 : ℚ) = blockMap μ a i j := by rw [ha]; simp [Matrix.single_apply]
    _ = _ := by
      rw [exp,Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro p _
      rw [Matrix.smul_apply,smul_eq_mul,coeff]
      ring

/-- Summing over columns contracts each representation with its inverse. -/
theorem fourier_weight (c : Shape N → ℚ)
    (hc : ∀ a : GrpAlg ℚ N, a.coeff 1 = ∑ μ, c μ * trace (blockMap μ a))
    (μ : Shape N) : c μ = (degree μ : ℚ) / (N.factorial : ℚ) := by
  let i := index μ (Classical.choice (syt_nonempty μ))
  have contract (p : Perm (Fin N)) :
      (∑ j, rho μ p i j * rho μ p⁻¹ j i) = 1 := by
    rw [← Matrix.mul_apply,← map_mul,mul_inv_cancel,map_one,Matrix.one_apply,if_pos rfl]
  have fac : (N.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  apply (eq_div_iff fac).mpr
  symm
  calc
    (degree μ : ℚ) = ∑ _ : Fin (degree μ), (1 : ℚ) := by simp
    _ = ∑ j : Fin (degree μ), ∑ p : Perm (Fin N),
        c μ * (rho μ p i j * rho μ p⁻¹ j i) :=
      Finset.sum_congr rfl (fun j _ => unit_sum c hc μ i j)
    _ = ∑ _ : Perm (Fin N), c μ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.mul_sum,contract,mul_one]
    _ = c μ * (N.factorial : ℚ) := by
      simp [Fintype.card_perm,nsmul_eq_mul,mul_comm]

/-- Fourier inversion in the normalization used by YoungSystem. -/
theorem fourier (a : GrpAlg ℚ N) (p : Perm (Fin N)) :
    a.coeff p = ∑ μ : Shape N, ((degree μ : ℚ) / (N.factorial : ℚ)) *
      trace (rho μ p⁻¹ * MonoidAlgebra.lift ℚ _ (Perm (Fin N)) (rho μ) a) := by
  obtain ⟨c,hc⟩ := coeff_one_expansion N
  rw [translated c hc a p]
  apply Finset.sum_congr rfl
  intro μ _
  exact congrArg (fun x : ℚ => x * trace (rho μ p⁻¹ * blockMap μ a))
    (fourier_weight c hc μ)

end NagataHigman.Seminormal
