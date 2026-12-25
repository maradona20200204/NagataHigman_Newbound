module

public import NagataHigman.TwoBlock.MatrixUnits
public import NagataHigman.TwoBlock.Cut

@[expose] public section
noncomputable section
namespace NagataHigman.Seminormal
open NagataHigman.Proofs Equiv Finset Matrix
open scoped Classical

variable {N : ℕ}

private def cycleShape (p : Perm (Fin N)) : Shape N :=
  Equiv.cast (congrArg Nat.Partition (Fintype.card_fin N)) p.partition

private theorem sameClass (p q : Perm (Fin N)) (h : cycleShape p = cycleShape q) :
    IsConj p q := by
  have e : p.partition = q.partition := by
    apply (Equiv.cast (congrArg Nat.Partition (Fintype.card_fin N))).injective
    exact h
  apply Perm.isConj_of_cycleType_eq
  rw [← Perm.filter_parts_partition_eq_cycleType (σ := p),
      ← Perm.filter_parts_partition_eq_cycleType (σ := q),e]

private def representative (μ : Shape N) : Perm (Fin N) :=
  if h : ∃ p, cycleShape p = μ then Classical.choose h else 1

private theorem rep_conj (p : Perm (Fin N)) :
    IsConj p (representative (cycleShape p)) := by
  have h : ∃ q, cycleShape q = cycleShape p := ⟨p,rfl⟩
  apply sameClass
  rw [representative,dif_pos h]
  exact (Classical.choose_spec h).symm

theorem block_perm (μ : Shape N) (p : Perm (Fin N)) :
    blockMap μ (perm ℚ p) = rho μ p := by
  simp [blockMap,perm,MonoidAlgebra.lift_single]

private theorem class_trace (μ : Shape N) (p q : Perm (Fin N)) (h : IsConj p q) :
    trace (rho μ p) = trace (rho μ q) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  rw [map_mul,map_mul,trace_mul_comm (rho μ g * rho μ p),
    ← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

private def characters (N : ℕ) : (Shape N → ℚ) →ₗ[ℚ] (Shape N → ℚ) where
  toFun c ν := ∑ μ, c μ * trace (rho μ (representative ν))
  map_add' c d := by funext ν; simp [add_mul,Finset.sum_add_distrib]
  map_smul' r c := by funext ν; simp [Finset.mul_sum,mul_assoc]

private theorem trace_combination (c : Shape N → ℚ) (a : GrpAlg ℚ N) :
    ∑ μ, c μ * trace (blockMap μ a) =
      ∑ p, a.coeff p * characters N c (cycleShape p) := by
  have exp (μ : Shape N) : blockMap μ a = ∑ p, a.coeff p • rho μ p := by
    conv_lhs => rw [← sum_coeff_smul_perm a]
    simp only [map_sum,map_smul,block_perm]
  simp_rw [exp,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  change _ = a.coeff p * ∑ μ, c μ * trace (rho μ (representative (cycleShape p)))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [← class_trace μ p _ (rep_conj p)]
  ring

private theorem characters_injective (N : ℕ) : Function.Injective (characters N) := by
  intro x y hxy
  apply sub_eq_zero.mp
  let c := x - y
  have hc : characters N c = 0 := by rw [show c = x - y from rfl,map_sub,hxy,sub_self]
  change c = 0
  funext μ
  let i := index μ (Classical.choice (syt_nonempty μ))
  let M : (ν : Shape N) → Matrix (Fin (degree ν)) (Fin (degree ν)) ℚ :=
    Pi.single μ (Matrix.single i i 1)
  obtain ⟨a,ha⟩ := blocks_surjective N M
  have eq (ν : Shape N) : blockMap ν a = M ν := congrFun ha ν
  have h := trace_combination c a
  simp only [hc,Pi.zero_apply,mul_zero,Finset.sum_const_zero,eq] at h
  rw [Finset.sum_eq_single_of_mem μ (mem_univ _)] at h
  · simpa [M,Matrix.trace_single_eq_same] using h
  · intro ν _ ne
    simp [M,Pi.single_eq_of_ne ne]

theorem coeff_one_expansion (N : ℕ) :
    ∃ c : Shape N → ℚ, ∀ a : GrpAlg ℚ N,
      a.coeff 1 = ∑ μ, c μ * trace (blockMap μ a) := by
  have onto := LinearMap.injective_iff_surjective.mp (characters_injective N)
  obtain ⟨c,hc⟩ := onto (fun ν => if representative ν = 1 then 1 else 0)
  refine ⟨c,?_⟩
  intro a
  have val (p : Perm (Fin N)) : characters N c (cycleShape p) = if p = 1 then 1 else 0 := by
    have e : representative (cycleShape p) = 1 ↔ p = 1 := by
      obtain ⟨g,hg⟩ := isConj_iff.mp (rep_conj p)
      rw [← hg]
      constructor
      · intro h
        calc
          p = g⁻¹ * (g * p * g⁻¹) * g := by group
          _ = 1 := by rw [h]; simp
      · intro h
        simp [h]
    rw [hc]
    simp only [e]
  rw [trace_combination]
  simp [val,mul_ite]

theorem blocks_injective (N : ℕ) :
    Function.Injective (fun a : GrpAlg ℚ N => fun μ : Shape N => blockMap μ a) := by
  intro a b h
  obtain ⟨c,hc⟩ := coeff_one_expansion N
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro p
  have at_p (x : GrpAlg ℚ N) : x.coeff p =
      ∑ μ, c μ * trace (blockMap μ (perm ℚ p⁻¹ * x)) := by
    rw [← hc,TwoBlock.perm_mul_coeff,inv_inv,mul_one]
  rw [at_p a,at_p b]
  apply Finset.sum_congr rfl
  intro μ _
  have e : blockMap μ a = blockMap μ b := congrFun h μ
  rw [map_mul,map_mul,e]

/-- The simultaneous rational tableau representation is a bijection. -/
theorem wedderburn (N : ℕ) :
    Function.Bijective (fun (a : GrpAlg ℚ N) (μ : Shape N) =>
      MonoidAlgebra.lift ℚ _ (Perm (Fin N)) (rho μ) a) :=
  ⟨blocks_injective N,blocks_surjective N⟩

/-- Fourier transform as a rational algebra isomorphism. -/
def wedderburnEquiv (N : ℕ) :
    GrpAlg ℚ N ≃ₐ[ℚ] ((μ : Shape N) → Matrix (Fin (degree μ)) (Fin (degree μ)) ℚ) :=
  AlgEquiv.ofBijective (AlgHom.pi (fun μ : Shape N => blockMap μ)) (wedderburn N)

end NagataHigman.Seminormal
