module

public import NagataHigman.TwoBlock.Energy
public import NagataHigman.Proofs.Arcs

@[expose] public section
noncomputable section
namespace NagataHigman.TwoBlock
open NagataHigman.Proofs Equiv Finset Matrix

variable {N : ℕ}
private theorem no_pair (hN : 2 < N) (p : P N) (x y i k : Fin N)
    (hx : p x = x) (hy : p y = y) (hne : x ≠ y) :
    ¬ IsFullCycle (swap i k * p) := by
  intro hf
  let s := swap i k * p
  have mx : s x ≠ x := fun h => not_isFullCycle_of_fixed h hf
  have my : s y ≠ y := fun h => not_isFullCycle_of_fixed h hf
  have hx' : x = i ∨ x = k := by
    by_contra! h
    exact mx (by simp [s, Perm.mul_apply, hx, Equiv.swap_apply_def, h.1, h.2])
  have hy' : y = i ∨ y = k := by
    by_contra! h
    exact my (by simp [s, Perm.mul_apply, hy, Equiv.swap_apply_def, h.1, h.2])
  have he : swap i k = swap x y := by
    rcases hx' with h|h <;> rcases hy' with g|g
    · exact (hne (h.trans g.symm)).elim
    · rw [h,g]
    · rw [h,g,Equiv.swap_comm]
    · exact (hne (h.trans g.symm)).elim
  have hsx : s x = y := by simp [s, he, hx]
  have hsy : s y = x := by simp [s, he, hy]
  have hall (z : Fin N) : z = x ∨ z = y := by
    obtain ⟨n,hn⟩ := (Arcs.sameCycle_of_isFullCycle hf x z).exists_nat_pow_eq
    have hp (r : ℕ) : (s ^ r) x = x ∨ (s ^ r) x = y := by
      induction r with
      | zero => exact Or.inl rfl
      | succ r ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h|h <;> simp [h,hsx,hsy]
    rw [← hn]
    exact hp n
  have hsub : (Finset.univ : Finset (Fin N)) ⊆ {x,y} := by
    intro z _
    simpa using hall z
  have hc := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hne] at hc
  omega

theorem fixed_support (hN : 2 < N) (f : G N) (hf : f ∈ cycleSpan ℚ N)
    (p : P N) (hp : (Z ℚ N * f).coeff p ≠ 0) (x y : Fin N)
    (hx : p x = x) (hy : p y = y) : x = y := by
  by_contra hne
  apply hp
  simp only [Z, jucysMurphy, Finset.sum_mul, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, perm_mul_coeff, swap_inv]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro i _
  exact coeff_eq_zero_of_mem_cycleSpan hf (no_pair hN p x y i k hx hy hne)

theorem total_coeff (g : G N) (p : P N) :
    (total g).coeff p = ∑ j : Fin N, if p j = j then g.coeff p else 0 := by
  rw [total_apply]
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, cut_coeff]

/-- Every nonzero coefficient has one of two strictly negative weights
in the defect pairing. This avoids constructing a normed group algebra. -/
theorem zero_of_energy (g : G N)
    (hs : ∀ p : P N, g.coeff p ≠ 0 → ∀ x y, p x = x → p y = y → x = y)
    (he : coeffPairing ℚ g (defect g) = 0) : g = 0 := by
  have hneg (p : P N) (hp : g.coeff p ≠ 0) :
      g.coeff p * (defect g).coeff p < 0 := by
    have hc : (total g).coeff p = g.coeff p ∨ (total g).coeff p = 0 := by
      rw [total_coeff]
      by_cases hex : ∃ j, p j = j
      · obtain ⟨j,hj⟩ := hex
        left
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro i _ hij
          exact ite_eq_right (fun hi => hij (hs p hp i j hi hj))
        · simp
      · right
        exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hi => hex ⟨i,hi⟩)
    have hn (k : ℕ) (a : G N) : (k • a).coeff p = (k : ℚ) * a.coeff p := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        smul_eq_mul]
    rw [defect, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, hn, hn]
    have hpos := sq_pos_of_ne_zero hp
    rcases hc with hc|hc <;> rw [hc] <;> push_cast
    · nlinarith
    · have h := mul_pos (show (0 : ℚ) < N + 4 by positivity) hpos
      nlinarith
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro p
  change g.coeff p = 0
  by_contra hp
  have ht : coeffPairing ℚ g (defect g) < 0 := by
    have hlt : (∑ q : P N, g.coeff q * (defect g).coeff q) <
        ∑ _q : P N, (0 : ℚ) := by
      apply Finset.sum_lt_sum
      · intro q _
        by_cases hq : g.coeff q = 0
        · rw [hq, zero_mul]
        · exact (hneg q hq).le
      · exact ⟨p, Finset.mem_univ _, hneg p hp⟩
    simpa only [coeffPairing, Finset.sum_const_zero] using hlt
  exact (ne_of_lt ht) he

end NagataHigman.TwoBlock
