module

public import NagataHigman.TwoBlock.Corners

@[expose] public section
noncomputable section
namespace NagataHigman.TwoBlock
open NagataHigman.Proofs Equiv Finset Matrix

variable {N : ℕ}
variable (Y : YoungSystem ℚ N) (l : Shape N)

abbrev stabSpace (j : Fin N) : Submodule ℚ (Mat Y l) :=
  Submodule.span ℚ ((Y.rho l : P N → Mat Y l) '' stab j)

private theorem conjugate_span (j t : Fin N) (A : Mat Y l) (ha : A ∈ stabSpace Y l t) :
    Y.rhoAlg l (τ j t) * A * Y.rhoAlg l (τ j t) ∈ stabSpace Y l j := by
  unfold stabSpace at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ,hσ,rfl⟩ := hx
    rw [τ, YoungSystem.rhoAlg_perm, ← map_mul, ← map_mul]
    apply Submodule.subset_span
    refine ⟨Equiv.swap t j * σ * Equiv.swap t j, ?_, rfl⟩
    change σ t = t at hσ
    change (Equiv.swap t j * σ * Equiv.swap t j) j = j
    simp [Perm.mul_apply, hσ]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

theorem in_stab (j : Fin N) (A : Mat Y l)
    (h : A * Y.rhoAlg l (X j) = Y.rhoAlg l (X j) * A) : A ∈ stabSpace Y l j := by
  let t : Fin N := ⟨N-1, by have := j.isLt; omega⟩
  have ht : t.val + 1 = N := by
    have := j.isLt
    change N-1+1 = N
    omega
  let r := Y.rhoAlg l (τ j t)
  have hr : r*r = 1 := swap_sq Y l j t
  have he : Y.rhoAlg l (jucysMurphy ℚ t) = r * Y.rhoAlg l (X j) * r := by
    rw [← starElem_top ℚ t ht]
    change Y.rhoAlg l (X t) = _
    rw [← swap_X j t, map_mul, map_mul]
  have hm : r*A*r ∈ stabSpace Y l t := by
    apply (restriction_of_young Y l t ht _).2
    rw [he]
    have cancel (a b : Mat Y l) : r*a*r*(r*b*r) = r*(a*b)*r := by
      calc
        _ = r*a*(r*r)*b*r := by noncomm_ring
        _ = _ := by rw [hr, mul_one]; noncomm_ring
    rw [cancel, cancel, h]
  have hh : r*(r*A*r)*r ∈ stabSpace Y l j := conjugate_span Y l j t _ hm
  rwa [← mul_assoc r (r*A) r, ← mul_assoc r r A, hr, one_mul, mul_assoc, hr, mul_one] at hh

theorem cut_on_commutant (j : Fin N) {e : G N} (he : e ∈ Y.block l)
    (he1 : Y.rhoAlg l e = 1) {a : G N} (ha : a ∈ Y.block l)
    (h : Y.rhoAlg l a * Y.rhoAlg l (X j) = Y.rhoAlg l (X j) * Y.rhoAlg l a) :
    Y.rhoAlg l (cut j a) = Y.rhoAlg l a * Y.rhoAlg l (cut j e) := by
  have lift (A : Mat Y l) (hA : A ∈ stabSpace Y l j) :
      ∃ b ∈ Y.block l, Y.rhoAlg l b = A ∧
        Y.rhoAlg l (cut j b) = A * Y.rhoAlg l (cut j e) := by
    unfold stabSpace at hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ,hσ,rfl⟩ := hx
      refine ⟨perm ℚ σ * e, left_mem Y l he _, ?_, ?_⟩
      · rw [map_mul, he1, mul_one, YoungSystem.rhoAlg_perm]
      · rw [cut_left j σ hσ, map_mul, YoungSystem.rhoAlg_perm]
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,hu,hu1,hu2⟩ := hx
      obtain ⟨v,hv,hv1,hv2⟩ := hy
      exact ⟨u+v, Submodule.add_mem _ hu hv, by simp [hu1,hv1,hu2,hv2,add_mul]⟩
    | smul c x _ hx =>
      obtain ⟨u,hu,hu1,hu2⟩ := hx
      exact ⟨c • u, Submodule.smul_mem _ c hu, by simp [hu1,hu2]⟩
  obtain ⟨b,hb,heq,hb'⟩ := lift _ (in_stab Y l j _ h)
  have hba := YoungSystem.eq_of_mem_block Y hb ha heq
  rwa [hba] at hb'

variable {Y l} {z : ℚ}

theorem Corner.sumU (c : Corner Y l z) : ∑ j, U Y l z j = 1 + 1 := by
  unfold U X
  rw [← map_sum, ← Finset.smul_sum, sum_starElem, map_smul, map_add, c.central,
    smul_add, smul_smul, c.sign, one_smul]

theorem Corner.U_cut (c : Corner Y l z) (j : Fin N) {a : G N} (ha : a ∈ Y.block l) :
    Y.rhoAlg l (cut j ((z • X j) * a)) = U Y l z j * Y.rhoAlg l (cut j a) ∧
    Y.rhoAlg l (cut j (a * (z • X j))) = Y.rhoAlg l (cut j a) * U Y l z j := by
  have hx : X j = Z ℚ N - S j := by unfold S; abel
  have hza : a * Z ℚ N = z • a := (Z_comm Y a).symm.trans (c.act ha)
  have hu : U Y l z j = 1 - z • Y.rhoAlg l (S j) := by
    rw [U, hx, map_smul, map_sub, c.central, smul_sub, smul_smul, c.sign, one_smul]
  rw [hu, hx, smul_mul_assoc z (Z ℚ N - S j) a, mul_smul_comm z a (Z ℚ N - S j),
    sub_mul (Z ℚ N) (S j) a, mul_sub a (Z ℚ N) (S j), c.act ha, hza]
  -- Keep the stabilizer sum opaque until both cut identities have fired.
  obtain ⟨hL,hR⟩ := cut_S j a
  generalize S j = s at hL hR ⊢
  constructor
  · rw [map_smul (cut j), map_sub (cut j), hL]
    simp only [map_smul, map_sub, map_mul, smul_sub, smul_smul, c.sign,
      one_smul, sub_mul, one_mul, smul_mul_assoc]
  · rw [map_smul (cut j), map_sub (cut j), hR]
    simp only [map_smul, map_sub, map_mul, smul_sub, smul_smul, c.sign,
      one_smul, mul_sub, mul_one, mul_smul_comm]

theorem U_comm_cut (Y : YoungSystem ℚ N) (l : Shape N) (z : ℚ) (j : Fin N) (a : G N) :
    Y.rhoAlg l (cut j a) * U Y l z j = U Y l z j * Y.rhoAlg l (cut j a) := by
  rw [U, ← map_mul, ← map_mul, mul_smul_comm, smul_mul_assoc, cut_comm]

end NagataHigman.TwoBlock
