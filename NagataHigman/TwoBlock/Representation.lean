module

public import NagataHigman.TwoBlock.Braid
public import NagataHigman.Proofs.JucysMurphy

@[expose] public section
noncomputable section
namespace NagataHigman.Seminormal
open Equiv Equiv.Perm Finset
open scoped Classical

variable {N : ℕ}

def cost (p : Perm (Fin N)) : ℕ :=
  ∑ i : Fin N, (N - i.val) * (p i).val

theorem decreases (p : Perm (Fin N)) (i j : Fin N)
    (h : j.val = i.val + 1) (d : p j < p i) :
    cost (p * swap i j) < cost p := by
  have ne : i ≠ j := by omega
  let s := (univ.erase i).erase j
  have splitSum (q : Perm (Fin N)) : cost q =
      (∑ k ∈ s, (N - k.val) * (q k).val) +
        (N - j.val) * (q j).val + (N - i.val) * (q i).val := by
    let f := fun k : Fin N => (N - k.val) * (q k).val
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm ne, mem_univ _⟩
    exact ((congrArg (· + f i) (sum_erase_add _ f hj)).trans
      (sum_erase_add _ f (mem_univ i))).symm
  have rest : (∑ k ∈ s, (N - k.val) * ((p * swap i j) k).val) =
      ∑ k ∈ s, (N - k.val) * (p k).val := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨kj,ki⟩ := mem_erase.mp hk
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne (mem_erase.mp ki).1 kj]
  rw [splitSum,splitSum p,rest,Perm.mul_apply,Perm.mul_apply,
    swap_apply_left,swap_apply_right,show N - i.val = N - j.val + 1 by omega]
  simp only [add_mul,one_mul]
  omega

structure Drop (p : Perm (Fin N)) where
  i : Fin N
  j : Fin N
  nextVal : j.val = i.val + 1
  desc : p j < p i

theorem hasDrop (p : Perm (Fin N)) (hp : p ≠ 1) : Nonempty (Drop p) := by
  by_contra no
  apply hp
  have mono : StrictMono p := by
    cases N with
    | zero => intro a; exact Fin.elim0 a
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro a
      have ne : p a.castSucc ≠ p a.succ := p.injective.ne a.castSucc_lt_succ.ne
      exact lt_of_not_ge fun ge => no ⟨⟨a.castSucc,a.succ,rfl,
        lt_of_le_of_ne ge (Ne.symm ne)⟩⟩
  exact Equiv.ext (fun x => congrFun mono.eq_id x)

theorem separate (i j k l : Fin N) (h : j.val = i.val + 1)
    (g : l.val = k.val + 1) (s : j < k) :
    swap i j * swap k l = swap k l * swap i j := by
  apply Equiv.ext
  intro t
  have ik : i ≠ k := by omega
  have il : i ≠ l := by omega
  have jk : j ≠ k := by omega
  have jl : j ≠ l := by omega
  have a := swap_apply_of_ne_of_ne ik il
  have b := swap_apply_of_ne_of_ne jk jl
  have c := swap_apply_of_ne_of_ne (Ne.symm ik) (Ne.symm jk)
  have d := swap_apply_of_ne_of_ne (Ne.symm il) (Ne.symm jl)
  by_cases ti : t = i
  · subst t; simp [a,b]
  by_cases tj : t = j
  · subst t; simp [a,b]
  by_cases tk : t = k
  · subst t; simp [c,d]
  by_cases tl : t = l
  · subst t; simp [c,d]
  simp [swap_apply_of_ne_of_ne ti tj,swap_apply_of_ne_of_ne tk tl]

theorem adjacent3 (i j k : Fin N) (h : j.val = i.val + 1)
    (g : k.val = j.val + 1) :
    swap i j * swap j k * swap i j = swap j k * swap i j * swap j k := by
  have a := Equiv.swap_mul_swap_mul_swap (x := i) (y := j) (z := k) (by omega) (by omega)
  have b := Equiv.swap_mul_swap_mul_swap (x := k) (y := j) (z := i) (by omega) (by omega)
  rw [Equiv.swap_comm j i,Equiv.swap_comm k j,Equiv.swap_comm i k] at b
  exact b.trans a.symm

variable (lam : Shape N) [Fintype (SYT lam)]

def action (p : Perm (Fin N)) : Matrix (SYT lam) (SYT lam) ℚ :=
  if hp : p = 1 then 1 else
    let d := Classical.choice (hasDrop p hp)
    action (p * swap d.i d.j) * swapMatrix lam d.i d.j
termination_by cost p
decreasing_by exact decreases p _ _ d.nextVal d.desc

def Step (p : Perm (Fin N)) : Prop :=
  ∀ i j : Fin N, j.val = i.val + 1 → p j < p i →
    action lam p = action lam (p * swap i j) * swapMatrix lam i j


theorem compareSteps (p : Perm (Fin N))
    (ih : ∀ q, cost q < cost p → Step lam q)
    (i j k l : Fin N) (h : j.val = i.val + 1) (g : l.val = k.val + 1)
    (a : p j < p i) (b : p l < p k) (ord : i ≤ k) :
    action lam (p * swap i j) * swapMatrix lam i j =
    action lam (p * swap k l) * swapMatrix lam k l := by
  have u := decreases p i j h a
  have v := decreases p k l g b
  rcases lt_trichotomy j k with sep | e | overlap
  · have x : (p * swap i j) l < (p * swap i j) k := by
      simpa only [Perm.mul_apply,swap_apply_of_ne_of_ne (show l ≠ i by omega)
        (show l ≠ j by omega),swap_apply_of_ne_of_ne (show k ≠ i by omega)
        (show k ≠ j by omega)] using b
    have y : (p * swap k l) j < (p * swap k l) i := by
      simpa only [Perm.mul_apply,swap_apply_of_ne_of_ne (show j ≠ k by omega)
        (show j ≠ l by omega),swap_apply_of_ne_of_ne (show i ≠ k by omega)
        (show i ≠ l by omega)] using a
    rw [ih _ u k l g x,ih _ v i j h y,mul_assoc p,mul_assoc p,
      separate i j k l h g sep,mul_assoc,mul_assoc _ (swapMatrix lam i j),
      distant lam i j k l h g sep]
  · subst k
    have il : i ≠ l := by omega
    have ij : i ≠ j := by omega
    have lj : l ≠ j := by omega
    have x : (p * swap i j) l < (p * swap i j) j := by
      simpa only [Perm.mul_apply,swap_apply_of_ne_of_ne (Ne.symm il) lj,
        swap_apply_right] using lt_trans b a
    have y : (p * swap j l) j < (p * swap j l) i := by
      simpa only [Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne ij il]
        using lt_trans b a
    have xx : (p * swap i j * swap j l) j < (p * swap i j * swap j l) i := by
      simpa only [Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne ij il,
        swap_apply_of_ne_of_ne (Ne.symm il) lj] using b
    have yy : (p * swap j l * swap i j) l < (p * swap j l * swap i j) j := by
      simpa only [Perm.mul_apply,swap_apply_right,swap_apply_of_ne_of_ne ij il,
        swap_apply_of_ne_of_ne (Ne.symm il) lj] using a
    have ux := (decreases _ _ _ g x).trans u
    have vy := (decreases _ _ _ h y).trans v
    have eq : p * swap i j * swap j l * swap i j =
        p * swap j l * swap i j * swap j l := by
      simpa only [mul_assoc] using congrArg (fun w => p * w) (adjacent3 i j l h g)
    rw [ih _ u j l g x,ih _ v i j h y,ih _ ux i j h xx,ih _ vy j l g yy,eq]
    simpa only [mul_assoc] using congrArg
      (fun w => action lam (p * swap j l * swap i j * swap j l) * w)
      (braid lam i j l h g)
  · have e : i = k := by omega
    have f : j = l := by omega
    subst k
    subst l
    rfl

theorem everyStep (p : Perm (Fin N)) : Step lam p := by
  induction p using (measure cost).wf.induction with
  | h p ih =>
    intro i j h a
    have hp : p ≠ 1 := by
      intro e
      subst p
      simp only [Perm.one_apply] at a
      omega
    let d := Classical.choice (hasDrop p hp)
    rw [action, dite_eq_right hp]
    rcases le_total d.i i with ord | ord
    · exact compareSteps lam p ih d.i d.j i j d.nextVal h d.desc a ord
    · exact (compareSteps lam p ih i j d.i d.j h d.nextVal a d.desc ord).symm

theorem action_one : action lam 1 = 1 := by rw [action,dite_eq_left rfl]

theorem action_swap (p : Perm (Fin N)) (i j : Fin N)
    (h : j.val = i.val + 1) :
    action lam (p * swap i j) = action lam p * swapMatrix lam i j := by
  rcases lt_or_gt_of_ne (p.injective.ne (show j ≠ i by omega)) with a | a
  · rw [everyStep lam p i j h a,mul_assoc,swap_square lam i j h,mul_one]
  · have b : (p * swap i j) j < (p * swap i j) i := by
      simpa only [Perm.mul_apply,swap_apply_left,swap_apply_right] using a
    rw [everyStep lam _ i j h b,mul_assoc p,Equiv.swap_mul_self,mul_one]

theorem action_mul (p q : Perm (Fin N)) :
    action lam (p*q) = action lam p * action lam q := by
  induction q using (measure cost).wf.induction with
  | h q ih =>
    by_cases e : q = 1
    · rw [e,mul_one,action_one,mul_one]
    obtain ⟨⟨i,j,h,a⟩⟩ := hasDrop q e
    have t := ih (q * swap i j) (decreases q i j h a)
    rw [← mul_assoc,action_swap lam (p*q) i j h] at t
    rw [everyStep lam q i j h a,← mul_assoc,← t,mul_assoc,
      swap_square lam i j h,mul_one]

/-- Rational representation in the standard tableau basis. -/
def representation : Perm (Fin N) →* Matrix (SYT lam) (SYT lam) ℚ where
  toFun := action lam
  map_one' := action_one lam
  map_mul' := action_mul lam

theorem representation_swap (i j : Fin N) (h : j.val = i.val + 1) :
    representation lam (swap i j) = swapMatrix lam i j := by
  change action lam (swap i j) = _
  simpa only [one_mul,action_one] using action_swap lam 1 i j h


open NagataHigman.Proofs Matrix

private theorem jm_step (i j : Fin N) (h : j.val = i.val + 1) :
    jucysMurphy ℚ j = perm ℚ (swap i j) * jucysMurphy ℚ i * perm ℚ (swap i j) +
      perm ℚ (swap i j) := by
  rw [perm_swap_mul_jucysMurphy_left ℚ i j h,sub_mul,mul_assoc,
    perm_swap_mul_self,mul_one,one_mul,sub_add_cancel]

/-- Reindex the representation by the finite ordinal used by YoungSystem. -/
def ordinalRepresentation {d : ℕ} (e : SYT lam ≃ Fin d) :
    Perm (Fin N) →* Matrix (Fin d) (Fin d) ℚ where
  toFun p := Matrix.reindexAlgEquiv ℚ ℚ e (representation lam p)
  map_one' := by rw [map_one,map_one]
  map_mul' p q := by rw [map_mul,map_mul]

theorem ordinal_jm {d : ℕ} (e : SYT lam ≃ Fin d) (k : Fin N) :
    MonoidAlgebra.lift ℚ _ (Perm (Fin N)) (ordinalRepresentation lam e)
      (jucysMurphy ℚ k) = Matrix.reindexAlgEquiv ℚ ℚ e (contentMatrix lam k) := by
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    by_cases z : k.val = 0
    · have emp : univ.filter (fun i : Fin N => i < k) = ∅ := by
        ext i
        simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
        omega
      rw [content_initial lam k z,jucysMurphy,emp,sum_empty,map_zero,map_zero]
    let i : Fin N := ⟨k.val - 1,by omega⟩
    have h : k.val = i.val + 1 := by dsimp [i]; omega
    have s : MonoidAlgebra.lift ℚ _ (Perm (Fin N)) (ordinalRepresentation lam e)
        (perm ℚ (swap i k)) = Matrix.reindexAlgEquiv ℚ ℚ e (swapMatrix lam i k) := by
      rw [perm,MonoidAlgebra.lift_single,one_smul]
      change Matrix.reindexAlgEquiv ℚ ℚ e (representation lam (swap i k)) = _
      rw [representation_swap lam i k h]
    rw [jm_step i k h,map_add,map_mul,map_mul,s,ih i (by omega),
      jm_recursion lam i k h,map_add,map_mul,map_mul]

theorem ordinal_basis {d : ℕ} (e : SYT lam ≃ Fin d) :
    ∃ b : Module.Basis (SYT lam) ℚ (Fin d → ℚ), ∀ T : SYT lam, ∀ k : Fin N,
      MonoidAlgebra.lift ℚ _ (Perm (Fin N)) (ordinalRepresentation lam e)
        (jucysMurphy ℚ k) *ᵥ b T = (T.content k : ℚ) • b T := by
  refine ⟨(Pi.basisFun ℚ (Fin d)).reindex e.symm, ?_⟩
  intro T k
  rw [ordinal_jm,Module.Basis.reindex_apply,Pi.basisFun_apply,Matrix.mulVec_single_one]
  funext i
  obtain ⟨U,rfl⟩ := e.surjective i
  change contentMatrix lam k (e.symm (e U)) (e.symm (e T)) =
    (T.content k : ℚ) * ((Pi.single (e T) 1 : Fin d → ℚ) (e U))
  rw [e.symm_apply_apply,e.symm_apply_apply]
  by_cases eq : U = T
  · subst U
    simp [contentMatrix]
  · simp [contentMatrix,Matrix.diagonal_apply,Pi.single_apply,eq,Ne.symm eq]

section Canonical

variable (μ : Shape N)
local instance finiteTableaux (ν : Shape N) : Fintype (SYT ν) := tableauFintype ν

def degree : ℕ := Fintype.card (SYT μ)

def rho : Perm (Fin N) →* Matrix (Fin (degree μ)) (Fin (degree μ)) ℚ :=
  ordinalRepresentation μ (Fintype.equivFin (SYT μ))

theorem youngBasis :
    ∃ b : Module.Basis (SYT μ) ℚ (Fin (degree μ) → ℚ), ∀ T : SYT μ, ∀ k : Fin N,
      MonoidAlgebra.lift ℚ _ (Perm (Fin N)) (rho μ) (jucysMurphy ℚ k) *ᵥ b T =
        (T.content k : ℚ) • b T :=
  ordinal_basis μ (Fintype.equivFin (SYT μ))

end Canonical

end NagataHigman.Seminormal
