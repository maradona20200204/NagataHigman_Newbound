module

public import NagataHigman.TwoBlock.Compression

@[expose] public section
noncomputable section
namespace NagataHigman.TwoBlock
open NagataHigman.Proofs Equiv Finset Matrix

variable {N : ℕ}
def total : G N →ₗ[ℚ] G N := ∑ j : Fin N, cut j

theorem total_apply (f : G N) : total f = ∑ j : Fin N, cut j f := by
  simp only [total, LinearMap.sum_apply]

variable {Y : YoungSystem ℚ N} {l m : Shape N} {z : ℚ}

theorem cut_zero (j : Fin N) {f : G N} (h : f ∈ cycleSpan ℚ N) : cut j f = 0 := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro p
  rw [cut_coeff, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split
  · rename_i hp
    exact coeff_eq_zero_of_mem_cycleSpan h (not_isFullCycle_of_fixed hp)
  · rfl

theorem common_predecessor (ca : Corner Y l z) (cb : Corner Y m (-z))
    {a b : G N} (ha : a ∈ Y.block l) (hb : b ∈ Y.block m)
    (h : ∀ j, cut j (a+b) = 0) (j : Fin N) : S j * cut j a = 0 := by
  have h₀ : cut j b = -cut j a := by
    have hh := h j
    rw [map_add, add_comm] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hh : cut j (S j * (S j * (a+b))) = 0 := by
    rw [(cut_S j _).1, (cut_S j _).1, h j, mul_zero, mul_zero]
  rw [mul_add, mul_add, ca.poly ha, cb.poly hb, map_add, map_smul, map_smul,
    (cut_S j _).1, (cut_S j _).1, h₀, mul_neg, mul_neg, neg_smul, smul_neg, neg_neg,
    ← add_smul] at hh
  have hn : 3*z + 3*z ≠ 0 := by
    intro he
    have hz := ca.sign
    have : z = 0 := by linarith
    simp [this] at hz
  exact (smul_eq_zero.mp hh).resolve_left hn

theorem restriction_identity (ca : Corner Y l z) (cb : Corner Y m (-z))
    {a b : G N} (ha : a ∈ Y.block l) (hb : b ∈ Y.block m)
    (h : ∀ j, cut j (a+b) = 0) :
    (2*(N+1)) • Y.rhoAlg l (total a) = (N+4) • Y.rhoAlg l a := by
  have hc (j : Fin N) := compression ca j ha (common_predecessor ca cb ha hb h j)
  rw [total_apply, map_sum, Finset.smul_sum]
  simp_rw [← hc]
  rw [show (∑ j : Fin N, B (U Y l z j) (Y.rhoAlg l a)) =
      (∑ j, U Y l z j) * Y.rhoAlg l a + Y.rhoAlg l a * (∑ j, U Y l z j) +
        N • Y.rhoAlg l a by
          simp only [B, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin]]
  rw [ca.sumU, add_mul, mul_add, one_mul, mul_one, add_smul]
  abel

/-- Counting measure on the coefficients, over the rational ground field. -/
def normSq (a : G N) : ℚ := coeffPairing ℚ a a

private theorem total_pairing (a : G N) :
    coeffPairing ℚ a (total a) = ∑ j : Fin N, normSq (cut j a) := by
  simp only [total_apply, normSq, coeffPairing, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Finset.mul_sum, cut_coeff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro p _
  split <;> simp

private theorem pairing_scale (a b : G N) (k : ℕ) :
    coeffPairing ℚ a (k • b) = (k : ℚ) * coeffPairing ℚ a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  simp only [coeffPairing, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Lemma 2. Interchange the two blocks and negate z for the second summand. -/
theorem restriction_norm (ca : Corner Y l z) (cb : Corner Y m (-z))
    {a b : G N} (ha : a ∈ Y.block l) (hb : b ∈ Y.block m)
    (h : ∀ j, cut j (a+b) = 0) :
    ∑ j : Fin N, normSq (cut j a) =
      ((N : ℚ) + 4) / (2 * ((N : ℚ) + 1)) * normSq a := by
  have eq : coeffPairing ℚ a ((2*(N+1)) • total a) =
      coeffPairing ℚ a ((N+4) • a) := by
    rw [YoungSystem.coeffPairing_eq_sum Y, YoungSystem.coeffPairing_eq_sum Y]
    apply Finset.sum_congr rfl
    intro μ _
    by_cases hμ : μ = l
    · subst μ
      rw [map_nsmul, map_nsmul, restriction_identity ca cb ha hb h]
    · have hz := (YoungSystem.phiMat_eq_zero_iff Y μ a).2
        ((YoungSystem.mem_block_iff Y).mp ha μ hμ)
      rw [hz, zero_mul, zero_mul]
  rw [pairing_scale, pairing_scale, total_pairing] at eq
  push_cast at eq
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
  exact eq

theorem excess_block (ca : Corner Y l z) (cb : Corner Y m (-z))
    {a b : G N} (ha : a ∈ Y.block l) (hb : b ∈ Y.block m)
    (h : a + b ∈ cycleSpan ℚ N) :
    Y.rhoAlg l ((N+1) • total (a-b) - (N+4) • (a-b)) = 0 := by
  have hb0 : Y.rhoAlg l b = 0 := by
    by_cases hlm : l = m
    · subst m
      have hn : z - -z ≠ 0 := by
        intro he
        have hz := ca.sign
        have : z = 0 := by linarith
        simp [this] at hz
      have hbz : b = 0 := (smul_eq_zero.mp (show (z - -z) • b = 0 by
        rw [sub_smul, ← ca.act hb, ← cb.act hb, sub_self])).resolve_left hn
      rw [hbz, map_zero]
    · exact (YoungSystem.mem_block_iff Y).mp hb l hlm
  have h₀ : total (a+b) = 0 := by
    rw [total_apply]
    exact Finset.sum_eq_zero (fun j _ => cut_zero j h)
  have ht : total (a-b) = total a + total a := by
    rw [map_add, add_comm] at h₀
    rw [map_sub, eq_neg_of_add_eq_zero_left h₀, sub_neg_eq_add]
  have he := restriction_identity ca cb ha hb (fun j => cut_zero j h)
  rw [two_mul, add_smul] at he
  rw [map_sub, map_nsmul, map_nsmul, ht, map_add, smul_add, he,
    map_sub, hb0, sub_zero, sub_self]

def defect (g : G N) : G N := (N+1) • total g - (N+4) • g

theorem two_block_energy (ca : Corner Y l z) (cb : Corner Y m (-z))
    {a b : G N} (ha : a ∈ Y.block l) (hb : b ∈ Y.block m)
    (h : a + b ∈ cycleSpan ℚ N) :
    coeffPairing ℚ (a-b) (defect (a-b)) = 0 := by
  have hl : Y.rhoAlg l (defect (a-b)) = 0 := excess_block ca cb ha hb h
  have ca' : Corner Y l (- -z) := by rw [neg_neg]; exact ca
  have hm : Y.rhoAlg m (defect (b-a)) = 0 :=
    excess_block cb ca' hb ha (by rw [add_comm]; exact h)
  have hm' : Y.rhoAlg m (defect (a-b)) = 0 := by
    have hn : defect (b-a) = -defect (a-b) := by
      rw [show b-a = -(a-b) by abel, defect, defect, map_neg, smul_neg, smul_neg]
      abel
    rwa [hn, map_neg, neg_eq_zero] at hm
  rw [YoungSystem.coeffPairing_eq_sum Y]
  apply Finset.sum_eq_zero
  intro μ _
  by_cases h₁ : μ = l
  · subst μ; simp [hl]
  by_cases h₂ : μ = m
  · subst μ; simp [hm']
  have hz : Y.rhoAlg μ (a-b) = 0 := by
    rw [map_sub, (YoungSystem.mem_block_iff Y).mp ha μ h₁,
      (YoungSystem.mem_block_iff Y).mp hb μ h₂, sub_self]
  rw [(YoungSystem.phiMat_eq_zero_iff Y μ _).2 hz, zero_mul, Matrix.trace_zero, mul_zero]

end NagataHigman.TwoBlock
