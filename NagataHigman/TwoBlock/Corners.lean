module

public import NagataHigman.TwoBlock.Cut

@[expose] public section
noncomputable section
namespace NagataHigman.TwoBlock
open NagataHigman.Proofs Equiv Finset Matrix

variable {N : ℕ}
abbrev Mat (Y : YoungSystem ℚ N) (l : Shape N) :=
  Matrix (Fin (Y.dim l)) (Fin (Y.dim l)) ℚ

def U (Y : YoungSystem ℚ N) (l : Shape N) (z : ℚ) (j : Fin N) :=
  Y.rhoAlg l (z • X j)

structure Corner (Y : YoungSystem ℚ N) (l : Shape N) (z : ℚ) : Prop where
  sign : z * z = 1
  central : Y.rhoAlg l (Z ℚ N) = z • (1 : Mat Y l)
  quadratic : ∀ j, U Y l z j * U Y l z j + U Y l z j = 2

variable (Y : YoungSystem ℚ N) (l : Shape N)

theorem swap_X (j k : Fin N) : τ j k * X j * τ j k = X k := by
  have h := perm_conj_starElem ℚ (Equiv.swap k j) j
  simpa [τ, X] using h

theorem swap_U (z : ℚ) (j k : Fin N) :
    Y.rhoAlg l (τ j k) * U Y l z j * Y.rhoAlg l (τ j k) = U Y l z k := by
  unfold U
  rw [← map_mul, ← map_mul, mul_smul_comm, smul_mul_assoc, swap_X]

theorem swap_sq (j k : Fin N) : Y.rhoAlg l (τ j k) * Y.rhoAlg l (τ j k) = 1 := by
  rw [← map_mul, τ, perm_swap_mul_self, map_one]

theorem corner_of_deleted (n : ℕ) (hn : 3 ≤ n) (a : Deleted)
    (hs : IsDeleted n a l) (hN : 0 < N) : Corner Y l (scalar a : ℚ) := by
  let top : Fin N := ⟨N-1, by omega⟩
  have ht : top.val + 1 = N := by change N - 1 + 1 = N; omega
  let z : ℚ := scalar a
  refine ⟨by cases a <;> norm_num [scalar], ?_, ?_⟩
  · rw [rho_Z, deleted_content_sum n hn a l hs]
  have htop : U Y l z top * U Y l z top + U Y l z top = 2 := by
    obtain ⟨b,hb⟩ := Y.youngBasis l
    apply BasisUnits.ext_basis b
    intro T
    have he : U Y l z top *ᵥ b T = (z * (T.content top : ℚ)) • b T := by
      have eig : Y.rhoAlg l (jucysMurphy ℚ top) *ᵥ b T =
          (T.content top : ℚ) • b T := hb T top
      rw [U, X, starElem_top ℚ top ht, map_smul, Matrix.smul_mulVec, eig, smul_smul]
    have hc : z * (T.content top : ℚ) = 1 ∨ z * (T.content top : ℚ) = -2 := by
      have h := top_content_in_table n hn a l hs T top ht
      cases a <;> simp [cornerContents] at h <;>
        rcases h with h|h <;> norm_num [z, scalar, h]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he,
      smul_smul, ← add_smul, show (2 : Mat Y l) = 1 + 1 from one_add_one_eq_two.symm,
      Matrix.add_mulVec, Matrix.one_mulVec]
    rcases hc with h|h <;> rw [h] <;> norm_num [two_smul]
  intro j
  let r := Y.rhoAlg l (τ top j)
  have hr : r * r = 1 := swap_sq Y l top j
  change U Y l z j * U Y l z j + U Y l z j = 2
  rw [← swap_U Y l z top j]
  let u := U Y l z top
  change r * u * r * (r * u * r) + r * u * r = 2
  calc
    _ = r * (u * u + u) * r := by
      rw [mul_assoc (r*u) r (r*u*r), ← mul_assoc r (r*u) r, ← mul_assoc r r u, hr, one_mul]
      noncomm_ring
    _ = 2 := by
      change r * (U Y l z top * U Y l z top + U Y l z top) * r = 2
      rw [htop, mul_two, add_mul, hr, one_add_one_eq_two]

theorem left_mem {a : G N} (ha : a ∈ Y.block l) (x : G N) : x * a ∈ Y.block l := by
  apply (YoungSystem.mem_block_iff Y).2
  intro μ h
  rw [map_mul, (YoungSystem.mem_block_iff Y).1 ha μ h, mul_zero]

theorem right_mem {a : G N} (ha : a ∈ Y.block l) (x : G N) : a * x ∈ Y.block l := by
  apply (YoungSystem.mem_block_iff Y).2
  intro μ h
  rw [map_mul, (YoungSystem.mem_block_iff Y).1 ha μ h, zero_mul]

variable {Y l} {z : ℚ}

theorem Corner.act (c : Corner Y l z) {a : G N} (ha : a ∈ Y.block l) :
    Z ℚ N * a = z • a := by
  apply YoungSystem.eq_of_mem_block Y (left_mem Y l ha _) ((Y.block l).smul_mem z ha)
  rw [map_mul, c.central, smul_mul_assoc, one_mul, map_smul]

theorem Corner.poly (c : Corner Y l z) {a : G N} (ha : a ∈ Y.block l) (j : Fin N) :
    S j * (S j * a) = (3*z) • (S j * a) := by
  have hc : Y.rhoAlg l (S j) = z • ((1 : Mat Y l) - U Y l z j) := by
    rw [S, map_sub, c.central, U, map_smul, smul_sub, smul_smul, c.sign, one_smul]
  refine YoungSystem.eq_of_mem_block Y (left_mem Y l (left_mem Y l ha (S j)) (S j))
    ((Y.block l).smul_mem (3*z) (left_mem Y l ha (S j))) ?_
  have hzz : 3*z*z = 3 := by rw [mul_assoc, c.sign, mul_one]
  simp only [map_mul, map_smul, hc, smul_mul_assoc, mul_smul_comm, smul_smul,
    c.sign, one_smul, hzz]
  rw [← mul_assoc]
  have h := c.quadratic j
  have hh : (1 - U Y l z j) * (1 - U Y l z j) = (3 : ℚ) • (1 - U Y l z j) := by
    rw [show (3 : ℚ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    simp only [sub_mul, mul_sub, one_mul, mul_one,
      show U Y l z j * U Y l z j = 2 - U Y l z j from eq_sub_of_add_eq h]
    rw [show (2 : Mat Y l) = 1 + 1 from one_add_one_eq_two.symm]
    abel
  rw [hh, smul_mul_assoc]

end NagataHigman.TwoBlock
