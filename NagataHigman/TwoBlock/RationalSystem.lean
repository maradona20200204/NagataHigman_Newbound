module

public import NagataHigman.TwoBlock.Fourier
public import NagataHigman.Proofs.SignTwist

@[expose] public section
noncomputable section
namespace NagataHigman.Seminormal
open NagataHigman.Proofs Equiv Matrix Finset
open scoped Classical

variable {N : ℕ} {μ : Shape N}

def transposeTab (T : SYT μ) : SYT μ.conjugate where
  pos i := (T.pos i).swap
  pos_injective := by
    intro i j h
    apply T.pos_injective
    simpa using congrArg Prod.swap h
  pos_mem i := by
    have e : Shape.diagram μ.conjugate = μ.diagram.transpose := by
      unfold Shape.diagram Nat.Partition.conjugate
      rw [YoungDiagram.ofPartition_toPartition]
    rw [e]
    apply YoungDiagram.mem_transpose.mpr
    simpa using T.pos_mem i
  pos_mono i j h₁ h₂ := T.pos_mono i j h₂ h₁

theorem transpose_content (T : SYT μ) (k : Fin N) :
    (transposeTab T).content k = -T.content k := by
  change ((T.pos k).1 : ℤ) - (T.pos k).2 = -(((T.pos k).2 : ℤ) - (T.pos k).1)
  rw [neg_sub]

private def twist (N : ℕ) : GrpAlg ℚ N →ₐ[ℚ] GrpAlg ℚ N :=
  MonoidAlgebra.lift ℚ _ (Perm (Fin N)) (sgnPerm ℚ N)

private theorem twice (a : GrpAlg ℚ N) : twist N (twist N a) = a := by
  simpa only [signTwist_eq_lift,twist] using signTwist_involutive (F := ℚ) a

private theorem twist_jm (k : Fin N) : twist N (jucysMurphy ℚ k) = -jucysMurphy ℚ k := by
  unfold jucysMurphy
  rw [map_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have ne := (mem_filter.mp hi).2.ne
  rw [twist,lift_sgnPerm_perm,sgnPerm_apply,Perm.sign_swap ne]
  simp

private theorem eigen_unit (T : SYT μ) (b : GrpAlg ℚ N)
    (hb : blockMap μ b = Matrix.single (index μ T) (index μ T) 1)
    (hz : ∀ ν : Shape N, ν ≠ μ → blockMap ν b = 0) (k : Fin N) :
    jucysMurphy ℚ k * b = (T.content k : ℚ) • b := by
  apply blocks_injective N
  funext ν
  change blockMap ν _ = blockMap ν _
  by_cases e : ν = μ
  · subst ν
    ext i j
    obtain ⟨U,rfl⟩ := (index μ).surjective i
    rw [jm_row,map_smul,Matrix.smul_apply,smul_eq_mul,hb]
    by_cases u : U = T
    · subst U; rfl
    simp [Ne.symm u]
  rw [map_mul,map_smul,hz ν e,mul_zero,smul_zero]

private theorem twisted_support (T : SYT μ) (b : GrpAlg ℚ N)
    (hb : blockMap μ b = Matrix.single (index μ T) (index μ T) 1)
    (hz : ∀ ν : Shape N, ν ≠ μ → blockMap ν b = 0)
    (ν : Shape N) (ne : ν ≠ μ.conjugate) : blockMap ν (twist N b) = 0 := by
  ext i j
  obtain ⟨U,rfl⟩ := (index ν).surjective i
  change blockMap ν (twist N b) (index ν U) j = 0
  by_contra nz
  apply ne
  apply shape_of_key U (transposeTab T)
  funext k
  have h := congrArg (twist N) (eigen_unit T b hb hz k)
  rw [map_mul,twist_jm,neg_mul,map_smul] at h
  have e := congrArg (fun a => blockMap ν a (index ν U) j) h
  rw [map_neg,Matrix.neg_apply,jm_row,map_smul,Matrix.smul_apply,smul_eq_mul,
    ← neg_mul] at e
  have eq : -U.content k = T.content k := by exact_mod_cast mul_right_cancel₀ nz e
  change U.content k = (transposeTab T).content k
  rw [transpose_content,← eq,neg_neg]

private theorem kernel_twist (μ : Shape N) (a : GrpAlg ℚ N)
    (ha : blockMap μ.conjugate a = 0) : blockMap μ (twist N a) = 0 := by
  ext i j
  obtain ⟨T,rfl⟩ := (index μ).surjective j
  obtain ⟨b,hb,hz⟩ := matrix_unit μ (index μ T) (index μ T)
  have z : a * twist N b = 0 := by
    apply blocks_injective N
    funext ν
    change blockMap ν _ = blockMap ν _
    rw [map_mul,map_zero]
    by_cases e : ν = μ.conjugate
    · subst ν; rw [ha,zero_mul]
    rw [twisted_support T b hb hz ν e,mul_zero]
  have t := congrArg (twist N) z
  rw [map_mul,twice,map_zero] at t
  have m := congrArg (blockMap μ) t
  rw [map_mul,hb,map_zero] at m
  have v := congrArg (fun A : Matrix (Fin (degree μ)) (Fin (degree μ)) ℚ =>
    A i (index μ T)) m
  simpa [Matrix.mul_single_apply_same] using v


private theorem block_onto (μ : Shape N) : Function.Surjective (blockMap μ) := by
  intro M
  let family : (ν : Shape N) → Matrix (Fin (degree ν)) (Fin (degree ν)) ℚ :=
    Pi.single μ M
  obtain ⟨a,ha⟩ := blocks_surjective N family
  have e : blockMap μ a = family μ := congrFun ha μ
  exact ⟨a, by simpa [family] using e⟩

private theorem descend {A B C : Type} [Ring A] [Ring B] [Ring C]
    [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ C]
    (f : A →ₐ[ℚ] B) (g : A →ₐ[ℚ] C) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (ker : ∀ a, f a = 0 ↔ g a = 0) :
    ∃ E : B ≃ₐ[ℚ] C, ∀ a, E (f a) = g a := by
  have same (a b : A) : f a = f b ↔ g a = g b := by
    simpa only [map_sub, sub_eq_zero] using ker (a - b)
  -- Equal kernels make the image independent of the chosen preimage.
  let L : B → C := fun x => g (Classical.choose (hf x))
  let R : C → B := fun y => f (Classical.choose (hg y))
  have left (a : A) : L (f a) = g a :=
    (same (Classical.choose (hf (f a))) a).mp (Classical.choose_spec (hf (f a)))
  have right (a : A) : R (g a) = f a :=
    (same (Classical.choose (hg (g a))) a).mpr (Classical.choose_spec (hg (g a)))
  let E : B ≃ₐ[ℚ] C := {
    toFun := L
    invFun := R
    left_inv := by
      intro x
      obtain ⟨a,rfl⟩ := hf x
      rw [left,right]
    right_inv := by
      intro y
      obtain ⟨a,rfl⟩ := hg y
      rw [right,left]
    map_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := hf x
      obtain ⟨b,rfl⟩ := hf y
      rw [← map_mul f,left,left,left,map_mul]
    map_add' := by
      intro x y
      obtain ⟨a,rfl⟩ := hf x
      obtain ⟨b,rfl⟩ := hf y
      rw [← map_add f,left,left,left,map_add]
    commutes' := by
      intro r
      rw [← f.commutes r,left,g.commutes]
  }
  exact ⟨E,left⟩

theorem sign_intertwiner (μ : Shape N) :
    ∃ Γ : (Fin (degree μ.conjugate) → ℚ) ≃ₗ[ℚ] (Fin (degree μ) → ℚ),
      ∀ (p : Perm (Fin N)) (v : Fin (degree μ.conjugate) → ℚ),
        Γ (rho μ.conjugate p *ᵥ v) =
          ((Perm.sign p : ℤ) : ℚ) • (rho μ p *ᵥ Γ v) := by
  let g := (blockMap μ).comp (twist N)
  have onto : Function.Surjective g :=
    (block_onto μ).comp (show Function.Involutive (twist N) from twice).surjective
  have ker (a : GrpAlg ℚ N) : blockMap μ.conjugate a = 0 ↔ g a = 0 := by
    refine ⟨kernel_twist μ a, fun h => ?_⟩
    have t : blockMap μ.conjugate.conjugate (twist N a) = 0 := by
      exact Eq.mpr (congrArg (fun ν : Shape N => blockMap ν (twist N a) = 0)
        (Nat.Partition.conjugate_conjugate μ)) h
    simpa only [twice] using kernel_twist μ.conjugate (twist N a) t
  obtain ⟨E,hE⟩ := descend (blockMap μ.conjugate) g (block_onto _) onto ker
  let F := Matrix.toLinAlgEquiv'.symm.trans (E.trans Matrix.toLinAlgEquiv')
  obtain ⟨Γ,hΓ⟩ := AlgEquiv.eq_linearEquivConjAlgEquiv F
  refine ⟨Γ,?_⟩
  intro p v
  have e := hE (perm ℚ p)
  rw [block_perm] at e
  change E _ = blockMap μ (twist N (perm ℚ p)) at e
  rw [twist,lift_sgnPerm_perm,sgnPerm_apply,map_smul,block_perm] at e
  have t : F (Matrix.toLinAlgEquiv' (rho μ.conjugate p)) =
      Matrix.toLinAlgEquiv' (E (rho μ.conjugate p)) := by
    simp only [F,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]
  rw [hΓ,e] at t
  have q := DFunLike.congr_fun t (Γ v)
  simpa [LinearEquiv.conjAlgEquiv_apply,LinearMap.comp_apply,
    Matrix.toLinAlgEquiv'_apply,Matrix.smul_mulVec] using q

def rationalSystem (N : ℕ) : YoungSystem ℚ N where
  dim := degree
  rho := rho
  wedderburn := wedderburn N
  fourier := fourier
  youngBasis := youngBasis
  signTwist := sign_intertwiner

end NagataHigman.Seminormal
