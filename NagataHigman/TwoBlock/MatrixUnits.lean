module

public import NagataHigman.TwoBlock.Representation

@[expose] public section
noncomputable section
namespace NagataHigman.Seminormal
open NagataHigman.Proofs Equiv Finset Matrix
open scoped Classical

variable {N : ℕ} {lam₁ lam₂ : Shape N}
local instance tabFinite (μ : Shape N) : Fintype (SYT μ) := tableauFintype μ

private theorem sameCell (T : SYT lam₁) (U : SYT lam₂) (k : Fin N)
    (prev : ∀ m < k, T.pos m = U.pos m)
    (r : (T.pos k).1 ≤ (U.pos k).1) (c : (T.pos k).2 ≤ (U.pos k).2) :
    T.pos k = U.pos k := by
  obtain ⟨m,hm,le⟩ := exists_le_of_le U (k := k) (c := T.pos k) r c
  rcases le.eq_or_lt with e | lt
  · subst m
    exact hm.symm
  exact (lt.ne (T.pos_injective ((prev m lt).trans hm))).elim

theorem shape_of_key (T : SYT lam₁) (U : SYT lam₂) (e : key T = key U) : lam₁ = lam₂ := by
  have pos (k : Fin N) : T.pos k = U.pos k := by
    induction k using WellFoundedLT.induction with
    | _ k ih =>
      have h : T.content k = U.content k := congrFun e k
      unfold SYT.content at h
      rcases le_total (T.pos k).1 (U.pos k).1 with r | r
      · exact sameCell T U k ih r (by omega)
      exact (sameCell U T k (fun m hm => (ih m hm).symm) r (by omega)).symm
  apply (YoungDiagram.equivPartition (n := N)).symm.injective
  apply Subtype.ext
  change lam₁.diagram = lam₂.diagram
  apply YoungDiagram.ext
  apply Finset.ext
  intro x
  constructor
  · intro hx
    obtain ⟨k,rfl⟩ := exists_pos_eq T hx
    rw [pos]
    exact U.pos_mem k
  · intro hx
    obtain ⟨k,rfl⟩ := exists_pos_eq U hx
    rw [← pos]
    exact T.pos_mem k

def index (μ : Shape N) : SYT μ ≃ Fin (degree μ) := Fintype.equivFin _

def blockMap (μ : Shape N) : GrpAlg ℚ N →ₐ[ℚ] Matrix (Fin (degree μ)) (Fin (degree μ)) ℚ :=
  MonoidAlgebra.lift ℚ _ (Perm (Fin N)) (rho μ)

theorem jm_row (μ : Shape N) (U : SYT μ) (k : Fin N) (a : GrpAlg ℚ N)
    (j : Fin (degree μ)) :
    blockMap μ (jucysMurphy ℚ k * a) (index μ U) j =
      (U.content k : ℚ) * blockMap μ a (index μ U) j := by
  have m : blockMap μ (jucysMurphy ℚ k) =
      Matrix.diagonal (fun i => (((index μ).symm i).content k : ℚ)) := by
    change MonoidAlgebra.lift ℚ _ (Perm (Fin N)) (ordinalRepresentation μ (index μ))
      (jucysMurphy ℚ k) = _
    rw [ordinal_jm]
    ext r s
    change contentMatrix μ k ((index μ).symm r) ((index μ).symm s) = _
    simp [contentMatrix,Matrix.diagonal_apply]
  rw [map_mul,m,Matrix.diagonal_mul,Equiv.symm_apply_apply]

private def factor (k : Fin N) (x y : ℚ) (a : GrpAlg ℚ N) :=
  (x-y)⁻¹ • (jucysMurphy ℚ k * a - y • a)

private theorem factor_row (μ : Shape N) (U : SYT μ) (k : Fin N) (x y : ℚ)
    (a : GrpAlg ℚ N) (j : Fin (degree μ)) :
    blockMap μ (factor k x y a) (index μ U) j =
      (x-y)⁻¹ * (((U.content k : ℚ) - y) * blockMap μ a (index μ U) j) := by
  simp only [factor,map_smul,map_sub,Matrix.smul_apply,Matrix.sub_apply,
    smul_eq_mul,jm_row,sub_mul]

private theorem interpolate (T : SYT lam₁) (s : Finset (Σ μ : Shape N, SYT μ)) :
    ∃ a : GrpAlg ℚ N,
      (∀ j, blockMap lam₁ a (index lam₁ T) j = (1 : Matrix (Fin (degree lam₁)) (Fin (degree lam₁)) ℚ) (index lam₁ T) j) ∧
      ∀ μ (U : SYT μ), Sigma.mk μ U ∈ s → key T ≠ key U →
        ∀ j, blockMap μ a (index μ U) j = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert v s _ ih =>
    obtain ⟨ν,V⟩ := v
    obtain ⟨a,ha,hz⟩ := ih
    by_cases same : key T = key V
    · refine ⟨a,ha,?_⟩
      intro μ U h ne j
      rcases mem_insert.mp h with e | hs
      · cases e
        exact (ne same).elim
      exact hz μ U hs ne j
    obtain ⟨k,hk⟩ := Function.ne_iff.mp same
    have diff : (T.content k : ℚ) - V.content k ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (show T.content k ≠ V.content k from hk)
    refine ⟨factor k (T.content k) (V.content k) a,?_,?_⟩
    · intro j
      rw [factor_row,← mul_assoc,inv_mul_cancel₀ diff,one_mul,ha]
    intro μ U h ne j
    rcases mem_insert.mp h with e | hs
    · cases e
      simp [factor_row]
    rw [factor_row,hz μ U hs ne j,mul_zero,mul_zero]


private def realizes (μ : Shape N) (i j : Fin (degree μ)) : Prop :=
  ∃ a : GrpAlg ℚ N, blockMap μ a = Matrix.single i j 1 ∧
    ∀ ν : Shape N, ν ≠ μ → blockMap ν a = 0

private theorem projection (μ : Shape N) (T : SYT μ) :
    realizes μ (index μ T) (index μ T) := by
  obtain ⟨a,ha,hz⟩ := interpolate T univ
  refine ⟨a,?_,?_⟩
  · ext i j
    obtain ⟨U,rfl⟩ := (index μ).surjective i
    by_cases eq : U = T
    · subst U
      rw [ha,Matrix.one_apply,Matrix.single_apply]
      simp
    have ne : key T ≠ key U := fun e => eq (key_injective e).symm
    rw [hz μ U (mem_univ _) ne j,Matrix.single_apply]
    simp [Ne.symm eq]
  intro ν ne
  ext i j
  obtain ⟨U,rfl⟩ := (index ν).surjective i
  exact hz ν U (mem_univ _) (fun e => ne (shape_of_key T U e).symm) j

private theorem edge_ne (μ : Shape N) (T U : SYT μ) (i j : Fin N)
    (h : j.val = i.val + 1) (p : U.pos = T.pos ∘ swap i j) :
    blockMap μ (perm ℚ (swap i j)) (index μ U) (index μ T) ≠ 0 := by
  have same : ¬ ((T.pos i).1 = (T.pos j).1 ∨ (T.pos i).2 = (T.pos j).2) :=
    fun e => no_swap_of_same_row_or_col T i j h e ⟨U,p⟩
  have gap := (content_gap_ne_one T i j h (fun e => same (.inl e))
    (fun e => same (.inr e))).1
  have ne : U ≠ T := by
    intro e
    subst U
    exact same (.inl (congrArg Prod.fst (show T.pos i = T.pos j by
      simpa using congrFun p i)))
  have m : blockMap μ (perm ℚ (swap i j)) =
      Matrix.reindexAlgEquiv ℚ ℚ (index μ) (swapMatrix μ i j) := by
    rw [blockMap,perm,MonoidAlgebra.lift_single,one_smul]
    change Matrix.reindexAlgEquiv ℚ ℚ (index μ) (representation μ (swap i j)) = _
    rw [representation_swap μ i j h]
  rw [m]
  change swapMatrix μ i j ((index μ).symm (index μ U)) ((index μ).symm (index μ T)) ≠ 0
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,swapped_column T U i j h p U,
    if_neg ne,if_pos rfl,zero_add]
  intro z
  have one := (sub_eq_zero.mp z).symm
  have d := diagonal_spec T i j h
  rw [one,one_mul] at d
  exact gap (by exact_mod_cast d)

private theorem extend_unit (μ : Shape N) (i j k : Fin (degree μ))
    (b : GrpAlg ℚ N) (nz : blockMap μ b k j ≠ 0)
    (left : realizes μ k k) (right : realizes μ j i) : realizes μ k i := by
  obtain ⟨a,ha,za⟩ := left
  obtain ⟨c,hc,zc⟩ := right
  refine ⟨(blockMap μ b k j)⁻¹ • (a*b*c),?_,?_⟩
  · rw [map_smul,map_mul,map_mul,ha,hc,Matrix.single_mul_mul_single,one_mul,mul_one]
    ext r s
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.single_apply]
    split <;> simp [nz]
  intro ν ne
  rw [map_smul,map_mul,zc ν ne,mul_zero,smul_zero]

theorem matrix_unit (μ : Shape N) (i j : Fin (degree μ)) :
    ∃ a : GrpAlg ℚ N, blockMap μ a = Matrix.single i j 1 ∧
      ∀ ν : Shape N, ν ≠ μ → blockMap ν a = 0 := by
  obtain ⟨T,rfl⟩ := (index μ).surjective j
  obtain ⟨U,rfl⟩ := (index μ).surjective i
  change realizes μ (index μ U) (index μ T)
  have path := connected_above N T U (by intro k hk; omega)
  induction path with
  | refl => exact projection μ T
  | @tail V W _ edge ih =>
    obtain ⟨k,l,h,_,p⟩ := edge
    exact extend_unit μ _ _ _ (perm ℚ (swap k l)) (edge_ne μ V W k l h p)
      (projection μ W) ih

theorem blocks_surjective (N : ℕ) :
    Function.Surjective (fun a : GrpAlg ℚ N => fun μ : Shape N => blockMap μ a) := by
  intro M
  choose a ha hz using (fun (μ : Shape N) (i j : Fin (degree μ)) => matrix_unit μ i j)
  refine ⟨∑ μ : Shape N, ∑ i, ∑ j, M μ i j • a μ i j,?_⟩
  funext ν
  change blockMap ν _ = M ν
  rw [map_sum,Finset.sum_eq_single_of_mem ν (mem_univ _)]
  · ext r s
    simp only [map_sum,map_smul,ha,Matrix.sum_apply,Matrix.smul_apply,
      Matrix.single_apply,smul_eq_mul]
    simp [ite_and,mul_ite]
  intro μ _ ne
  have zero (i j : Fin (degree μ)) := hz μ i j ν (Ne.symm ne)
  simp only [map_sum,map_smul,zero,smul_zero,Finset.sum_const_zero]

end NagataHigman.Seminormal
