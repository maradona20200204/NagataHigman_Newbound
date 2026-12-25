module

public import NagataHigman.TwoBlock.Commutant

@[expose] public section
noncomputable section
namespace NagataHigman.TwoBlock
open NagataHigman.Proofs Equiv Finset Matrix

variable {N : ℕ}
section Algebra
variable {R : Type*} [Ring R]

def B (u a : R) := u*a + a*u + a
def W (u : R) := u+u+1

theorem B_comm (u a : R) (hu : u*u + u = 2) : B u a * u = u * B u a := by
  calc
    _ = u*a*u + a*(u*u+u) := by unfold B; noncomm_ring
    _ = (u*u+u)*a + u*a*u := by rw [hu, mul_two, two_mul]; abel
    _ = _ := by unfold B; noncomm_ring

theorem WW (u : R) (hu : u*u + u = 2) : W u * W u = 9 := by
  calc
    _ = 4*(u*u+u)+1 := by unfold W; noncomm_ring
    _ = 9 := by rw [hu]; norm_num

end Algebra

variable {Y : YoungSystem ℚ N} {l : Shape N} {z : ℚ}

private theorem block_transfer (c : Corner Y l z) (j : Fin N)
    {e : G N} (he : e ∈ Y.block l) (he1 : Y.rhoAlg l e = 1)
    {a : G N} (ha : a ∈ Y.block l) :
    B (U Y l z j) (Y.rhoAlg l a) * Y.rhoAlg l (cut j e) =
      Y.rhoAlg l (cut j a) * W (U Y l z j) := by
  let b := B (z • X j) a
  have hb : b ∈ Y.block l := (Y.block l).add_mem
    ((Y.block l).add_mem (left_mem Y l ha _) (right_mem Y l ha _)) ha
  have hB : Y.rhoAlg l b = B (U Y l z j) (Y.rhoAlg l a) := by
    simp only [b, B, map_add, map_mul, U]
  have hc : Y.rhoAlg l b * Y.rhoAlg l (X j) = Y.rhoAlg l (X j) * Y.rhoAlg l b := by
    have hx : Y.rhoAlg l (X j) = z • U Y l z j := by
      rw [U, map_smul, smul_smul, c.sign, one_smul]
    rw [hB, hx, mul_smul_comm, smul_mul_assoc, B_comm _ _ (c.quadratic j)]
  rw [← hB, ← cut_on_commutant Y l j he he1 hb hc]
  obtain ⟨hl,hr⟩ := c.U_cut j ha
  simp only [b, B, map_add, hl, hr, W, mul_add, mul_one, U_comm_cut]

private theorem coset_transfer (c : Corner Y l z) (j : Fin N)
    {e : G N} (he : e ∈ Y.block l) (he1 : Y.rhoAlg l e = 1) :
    ((1+1) + N • (U Y l z j + 1)) * Y.rhoAlg l (cut j e) = W (U Y l z j) := by
  let r := Y.rhoAlg l
  let u := U Y l z j
  have hh (k : Fin N) :
      (U Y l z k + (u+1)) * r (cut j e) =
        r (τ j k * cut j (τ j k * e)) * W u := by
    have h := block_transfer c j he he1 (left_mem Y l he (τ j k))
    rw [map_mul (Y.rhoAlg l) (τ j k) e, he1, mul_one] at h
    have heq : U Y l z k + (u+1) = r (τ j k) * B u (r (τ j k)) := by
      rw [← swap_U Y l z j k]
      change r (τ j k) * u * r (τ j k) + (u+1) = _
      rw [B, mul_add, mul_add, ← mul_assoc, ← mul_assoc (r (τ j k)) (r (τ j k)),
        show r (τ j k) * r (τ j k) = 1 from swap_sq Y l j k, one_mul, add_assoc]
    rw [heq, mul_assoc, h]
    rw [map_mul r (τ j k) (cut j (τ j k * e)), mul_assoc (r (τ j k)) (r (cut j (τ j k * e)))]
  have hsum := congrArg (fun v : Fin N → Mat Y l => ∑ k, v k) (funext hh)
  try dsimp only at hsum
  rw [← Finset.sum_mul, Finset.sum_add_distrib, c.sumU, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul, ← map_sum, cosets] at hsum
  change _ = Y.rhoAlg l e * W u at hsum
  rwa [he1, one_mul] at hsum

/-- The stabilizer compression on the common predecessor, obtained by
summing the N cosets instead of choosing orthonormal matrix units. -/
theorem compression (c : Corner Y l z) (j : Fin N) {a : G N} (ha : a ∈ Y.block l)
    (hs : S j * cut j a = 0) :
    B (U Y l z j) (Y.rhoAlg l a) =
      (2 * (N+1)) • Y.rhoAlg l (cut j a) := by
  obtain ⟨e,he,he1⟩ := YoungSystem.exists_mem_block Y l 1
  let u := U Y l z j
  let b := B u (Y.rhoAlg l a)
  let t := Y.rhoAlg l (cut j a)
  let K : Mat Y l := (1+1) + N • (u+1)
  have hc : b * u = u * b := B_comm _ _ (c.quadratic j)
  have hK : b*K = K*b := by
    simp only [K, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hc]
  have h₁ : K * Y.rhoAlg l (cut j e) = W u := coset_transfer c j he he1
  have h₂ : b * Y.rhoAlg l (cut j e) = t * W u := block_transfer c j he he1 ha
  have h₃ : b * W u = K * t * W u := by
    calc
      _ = b * (K * Y.rhoAlg l (cut j e)) := by rw [h₁]
      _ = _ := by rw [← mul_assoc, hK, mul_assoc, h₂, mul_assoc]
  have h₄ : b = K * t := by
    have hw := congrArg (fun x => x * W u) h₃
    change b * W u * W u = K * t * W u * W u at hw
    rw [mul_assoc, mul_assoc (K*t), WW u (c.quadratic j)] at hw
    have hn : (9 : Mat Y l) = (9 : ℚ) • (1 : Mat Y l) := by
      rw [show (9 : ℚ) = ((9 : ℕ) : ℚ) by norm_num, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
      norm_num
    rw [hn, mul_smul_comm, mul_smul_comm, mul_one, mul_one] at hw
    have hh : (9 : ℚ) • (b - K * t) = 0 := by rw [smul_sub, hw, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (by norm_num))
  have hut : u*t = t := by
    have hz := congrArg (Y.rhoAlg l) hs
    rw [map_mul (Y.rhoAlg l) (S j) (cut j a), S, map_sub, c.central, sub_mul, smul_mul_assoc, one_mul, map_zero] at hz
    change U Y l z j * Y.rhoAlg l (cut j a) = _
    rw [U, map_smul, smul_mul_assoc, ← sub_eq_zero.mp hz, smul_smul, c.sign, one_smul]
  change b = (2 * (N+1)) • t
  rw [h₄]
  simp only [K, add_mul, smul_mul_assoc, one_mul, hut, smul_add, two_mul, add_smul, one_smul]
  abel

end NagataHigman.TwoBlock
