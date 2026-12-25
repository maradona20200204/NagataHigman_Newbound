module

public import NagataHigman.TwoBlock.Distant

@[expose] public section
noncomputable section
namespace NagataHigman.Seminormal
open NagataHigman.Proofs Equiv Matrix
open scoped Classical

variable {N : ℕ} {lam : Shape N}

theorem second_content_ne (T : SYT lam) (i j k : Fin N)
    (h : j.val = i.val + 1) (g : k.val = j.val + 1) :
    T.content i ≠ T.content k := by
  intro e
  unfold SYT.content at e
  have back : ¬ ((T.pos k).1 ≤ (T.pos i).1 ∧ (T.pos k).2 ≤ (T.pos i).2) := by
    rintro ⟨a,b⟩
    have := T.pos_mono k i a b
    omega
  have hr : (T.pos i).1 < (T.pos k).1 := by omega
  have hc : (T.pos i).2 < (T.pos k).2 := by omega
  have mid (x y : ℕ) (a : (T.pos i).1 ≤ x) (b : (T.pos i).2 ≤ y)
      (c : x ≤ (T.pos k).1) (d : y ≤ (T.pos k).2)
      (u : T.pos i ≠ (x,y)) (v : T.pos k ≠ (x,y)) : T.pos j = (x,y) := by
    obtain ⟨m,hm,le⟩ := exists_le_of_le T (k := k) (c := (x,y)) c d
    have lo := T.pos_mono i m (by rw [hm]; exact a) (by rw [hm]; exact b)
    have mi : m ≠ i := by rintro rfl; contradiction
    have mk : m ≠ k := by rintro rfl; contradiction
    rwa [show j = m by omega]
  have p := mid (T.pos i).1 (T.pos k).2 le_rfl hc.le hr.le le_rfl
    (by simp only [Ne,Prod.ext_iff]; omega) (by simp only [Ne,Prod.ext_iff]; omega)
  have q := mid (T.pos k).1 (T.pos i).2 hr.le le_rfl le_rfl hc.le
    (by simp only [Ne,Prod.ext_iff]; omega) (by simp only [Ne,Prod.ext_iff]; omega)
  have := congrArg Prod.fst (p.symm.trans q)
  exact hr.ne this

private theorem outside (lam : Shape N) [Fintype (SYT lam)] (i j k : Fin N)
    (a : k ≠ i) (b : k ≠ j) :
    contentMatrix lam k * swapMatrix lam i j = swapMatrix lam i j * contentMatrix lam k := by
  ext R T
  unfold contentMatrix
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases e : R = T
  · subst R
    exact mul_comm _ _
  by_cases u : key R = key T ∘ swap i j
  · have eq : R.content k = T.content k := by
      simpa [key,swap_apply_of_ne_of_ne a b] using congrFun u k
    rw [eq,mul_comm]
  simp [swapMatrix,e,u]

private theorem backwards {M : Type*} [Ring M] (X Y A : M)
    (aa : A*A = 1) (s : Y*A = A*X + 1) : X*A = A*Y - 1 := by
  have t := congrArg (fun z => A*z*A) s
  try dsimp only at t
  rw [mul_add,mul_one,add_mul,← mul_assoc A A X,aa,one_mul,
    mul_assoc A (Y*A) A,mul_assoc Y A A,aa,mul_one] at t
  exact eq_sub_iff_add_eq.mpr t.symm

private theorem move {M : Type*} [Ring M] (X Y Z A B : M) (e : M)
    (aa : A*A = 1) (bb : B*B = 1) (xa : X*A = A*Y + e)
    (yb : Y*B = B*Z + e) (xb : X*B = B*X) (za : Z*A = A*Z)
    (ea : e*A = A*e) (eb : e*B = B*e) :
    X*(A*B*A-B*A*B) = (A*B*A-B*A*B)*Z := by
  have t : X*(A*B*A) = A*B*A*Z + e + B*A*e := by
    have r : A*e*A = e := by rw [mul_assoc,ea,← mul_assoc,aa,one_mul]
    have s : e*B*A = B*A*e := by rw [eb,mul_assoc,ea,mul_assoc]
    rw [← mul_assoc,← mul_assoc X A B,xa,add_mul,add_mul,s,
      mul_assoc A Y B,yb,mul_add,add_mul,r,mul_assoc A (B*Z) A,
      mul_assoc B Z A,za]
    simp only [mul_assoc]
  have u : X*(B*A*B) = B*A*B*Z + B*A*e + e := by
    have r : B*e*B = e := by rw [mul_assoc,eb,← mul_assoc,bb,one_mul]
    rw [← mul_assoc,← mul_assoc X B A,xb,mul_assoc B X A,xa,
      mul_add,add_mul,r,mul_assoc B (A*Y) B,mul_assoc A Y B,yb,
      mul_add,mul_add]
    simp only [mul_assoc]
  rw [mul_sub,t,u,sub_mul]
  abel

private def flipped (T R : SYT lam) (x y : Fin N) : Prop :=
  R.pos = T.pos ∘ swap x y

private theorem support {T R : SYT lam} {i j : Fin N} (h : j.val = i.val + 1)
    (nz : swapMatrix lam i j R T ≠ 0) : R = T ∨ flipped T R i j := by
  by_cases e : R = T
  · exact Or.inl e
  right
  apply key_to_pos T R i j h
  by_contra he
  simp [swapMatrix,e,he] at nz

private theorem path_forced (T U V R : SYT lam) (x y z : Fin N)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (rx : R.content x = T.content z) (rz : R.content z = T.content x)
    (tx : T.content x ≠ T.content z) (ty : T.content y ≠ T.content z)
    (yx : T.content y ≠ T.content x)
    (a : U = T ∨ flipped T U x y) (b : V = U ∨ flipped U V y z)
    (c : R = V ∨ flipped V R x y) :
    flipped T U x y ∧ flipped U V y z ∧ flipped V R x y := by
  have f (P Q : SYT lam) (i j : Fin N) (u : flipped P Q i j) (t : Fin N) :
      Q.content t = P.content (swap i j t) := congrFun (swapped_key P Q i j u) t
  have sz := swap_apply_of_ne_of_ne (Ne.symm xz) (Ne.symm yz)
  have sx := swap_apply_of_ne_of_ne xy xz
  have vz : V.content z = T.content x := by
    rcases c with e | e
    · rwa [← e]
    · rwa [f _ _ _ _ e,sz] at rz
  have uz : U.content z = T.content z := by
    rcases a with e | e
    · rw [e]
    · rw [f _ _ _ _ e,sz]
  have bv : flipped U V y z := b.resolve_left (by
    intro e
    rw [e,uz] at vz
    exact tx vz.symm)
  have au : flipped T U x y := a.resolve_left (by
    intro e
    rw [f _ _ _ _ bv,swap_apply_right,e] at vz
    exact yx vz)
  refine ⟨au,bv,c.resolve_left ?_⟩
  intro e
  rw [e,f _ _ _ _ bv,sx,f _ _ _ _ au,swap_apply_left] at rx
  exact ty rx

private theorem reverse_path (T U V R : SYT lam) (x y z : Fin N)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : flipped T U x y) (b : flipped U V y z) :
    flipped V R x y ↔ flipped T R x z := by
  unfold flipped at *
  rw [b,a]
  have e : ((T.pos ∘ swap x y) ∘ swap y z) ∘ swap x y = T.pos ∘ swap x z := by
    funext t
    by_cases tx : t = x
    · subst t
      simp [swap_apply_of_ne_of_ne (Ne.symm xz) (Ne.symm yz)]
    by_cases ty : t = y
    · subst t
      simp [swap_apply_of_ne_of_ne xy xz,swap_apply_of_ne_of_ne (Ne.symm xy) yz]
    by_cases tz : t = z
    · subst t
      simp [swap_apply_of_ne_of_ne (Ne.symm xz) (Ne.symm yz)]
    simp [swap_apply_of_ne_of_ne tx ty,swap_apply_of_ne_of_ne ty tz,swap_apply_of_ne_of_ne tx tz]
  rw [e]

private theorem make_flip (T R : SYT lam) (x y a b : Fin N)
    (h : y.val = x.val + 1 ∨ x.val = y.val + 1)
    (rev : (x < y ∧ b < a) ∨ (y < x ∧ a < b))
    (pa : T.pos x = R.pos a) (pb : T.pos y = R.pos b) :
    ∃ U, flipped T U x y := by
  rcases h with h | h
  · have ok : ¬ ((T.pos x).1 ≤ (T.pos y).1 ∧ (T.pos x).2 ≤ (T.pos y).2) := by
      rw [pa,pb]
      rintro ⟨r,c⟩
      have := R.pos_mono a b r c
      omega
    exact ⟨_,swapSYT_pos T x y h ok⟩
  · have ok : ¬ ((T.pos y).1 ≤ (T.pos x).1 ∧ (T.pos y).2 ≤ (T.pos x).2) := by
      rw [pa,pb]
      rintro ⟨r,c⟩
      have := R.pos_mono b a r c
      omega
    exact ⟨swapSYT T y x h ok, by unfold flipped; rw [Equiv.swap_comm x y]; rfl⟩


private theorem triple (lam : Shape N) [Fintype (SYT lam)]
    (A B : Matrix (SYT lam) (SYT lam) ℚ) (w : ℤ → ℤ → ℚ)
    (x y z : Fin N) (h : (y.val = x.val + 1 ∧ z.val = y.val + 1) ∨
      (x.val = y.val + 1 ∧ y.val = z.val + 1))
    (sa : ∀ P Q, A Q P ≠ 0 → Q = P ∨ flipped P Q x y)
    (sb : ∀ P Q, B Q P ≠ 0 → Q = P ∨ flipped P Q y z)
    (wa : ∀ P Q, flipped P Q x y → A Q P = w (P.content x) (P.content y))
    (wb : ∀ P Q, flipped P Q y z → B Q P = w (P.content y) (P.content z))
    (T R : SYT lam) (rx : R.content x = T.content z) (rz : R.content z = T.content x)
    (tx : T.content x ≠ T.content z) (ty : T.content y ≠ T.content z)
    (yx : T.content y ≠ T.content x) :
    (A * B * A) R T = if flipped T R x z then
      w (T.content y) (T.content z) * w (T.content x) (T.content z) *
        w (T.content x) (T.content y) else 0 := by
  have xy : x ≠ y := by omega
  have xz : x ≠ z := by omega
  have yz : y ≠ z := by omega
  have path (U V : SYT lam) (nz : A R V * B V U * A U T ≠ 0) :=
    path_forced T U V R x y z xy xz yz rx rz tx ty yx
      (sa T U (fun e => nz (by rw [e,mul_zero])))
      (sb U V (fun e => nz (by rw [e,mul_zero,zero_mul])))
      (sa V R (fun e => nz (by rw [e,zero_mul,zero_mul])))
  rw [Matrix.mul_apply]
  have expand (U : SYT lam) : (A * B) R U = ∑ V, A R V * B V U := Matrix.mul_apply
  simp_rw [expand,Finset.sum_mul]
  split
  next hr =>
    have q : R.pos = T.pos ∘ swap x z := hr
    obtain ⟨U,hu⟩ := make_flip T R x y z y (by omega) (by omega)
      (by simp [q]) (by simp [q,swap_apply_of_ne_of_ne (Ne.symm xy) yz])
    have p : U.pos = T.pos ∘ swap x y := hu
    obtain ⟨V,hv⟩ := make_flip U R y z z x (by omega) (by omega)
      (by simp [p,q]) (by simp [p,q,swap_apply_of_ne_of_ne (Ne.symm xz) (Ne.symm yz)])
    have r := (reverse_path T U V R x y z xy xz yz hu hv).mpr hr
    rw [Finset.sum_eq_single_of_mem U (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem V (Finset.mem_univ _)]
      · rw [wa V R r,wb U V hv,wa T U hu]
        have v : V.pos = U.pos ∘ swap y z := hv
        simp [SYT.content,v,p,swap_apply_of_ne_of_ne xy xz,
          swap_apply_of_ne_of_ne (Ne.symm xz) (Ne.symm yz)]
      · intro W _ ne
        by_contra nz
        have hw : W.pos = U.pos ∘ swap y z := (path U W nz).2.1
        exact ne (syt_ext (hw.trans (show V.pos = U.pos ∘ swap y z from hv).symm))
    · intro W _ ne
      apply Finset.sum_eq_zero
      intro L _
      by_contra nz
      have hw : W.pos = T.pos ∘ swap x y := (path W L nz).1
      exact ne (syt_ext (hw.trans p.symm))
  next hr =>
    apply Finset.sum_eq_zero
    intro U _
    apply Finset.sum_eq_zero
    intro V _
    by_contra nz
    obtain ⟨a,b,c⟩ := path U V nz
    exact hr ((reverse_path T U V R x y z xy xz yz a b).mp c)

private def weight (a b : ℤ) : ℚ := 1 - 1 / ((b : ℚ) - a)

private theorem weight_eq (i j : Fin N) (h : j.val = i.val + 1)
    (P Q : SYT lam) (u : flipped P Q i j) :
    swapMatrix lam i j Q P = weight (P.content i) (P.content j) := by
  have e : Q ≠ P := by
    intro e
    subst Q
    have eq : P.pos i = P.pos j := by
      simpa using congrFun (show P.pos = P.pos ∘ swap i j from u) i
    have := P.pos_injective eq
    omega
  simp [swapMatrix,e,swapped_key P Q i j u,diagonal,weight]

private theorem flip_symm (P Q : SYT lam) (i j : Fin N) :
    flipped P Q i j ↔ flipped P Q j i := by unfold flipped; rw [Equiv.swap_comm i j]

private theorem endpoint (lam : Shape N) [Fintype (SYT lam)]
    (D : Matrix (SYT lam) (SYT lam) ℚ) (R T : SYT lam) (i k : Fin N)
    (nz : D R T ≠ 0) (eq : contentMatrix lam i * D = D * contentMatrix lam k) :
    R.content i = T.content k := by
  have e := congrArg (fun M : Matrix (SYT lam) (SYT lam) ℚ => M R T) eq
  try dsimp only at e
  unfold contentMatrix at e
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (D R T)] at e
  exact_mod_cast mul_right_cancel₀ nz e


/-- The braid relation on every standard tableau space over the rationals. -/
theorem braid (lam : Shape N) [Fintype (SYT lam)] (i j k : Fin N)
    (h : j.val = i.val + 1) (g : k.val = j.val + 1) :
    swapMatrix lam i j * swapMatrix lam j k * swapMatrix lam i j =
    swapMatrix lam j k * swapMatrix lam i j * swapMatrix lam j k := by
  let A := swapMatrix lam i j
  let B := swapMatrix lam j k
  let D := A*B*A-B*A*B
  have aa := swap_square lam i j h
  have bb := swap_square lam j k g
  have sa := content_step lam i j h
  have sb := content_step lam j k g
  have xb := outside lam j k i (by omega) (by omega)
  have za := outside lam i j k (by omega) (by omega)
  have left : contentMatrix lam i * D = D * contentMatrix lam k :=
    move (contentMatrix lam i) (contentMatrix lam j) (contentMatrix lam k) A B (-1) aa bb (by simpa only [sub_eq_add_neg] using backwards _ _ _ aa sa)
      (by simpa only [sub_eq_add_neg] using backwards _ _ _ bb sb) xb za
      (by simp) (by simp)
  have right : contentMatrix lam k * (-D) = (-D) * contentMatrix lam i := by
    unfold D
    rw [neg_sub]
    exact move (contentMatrix lam k) (contentMatrix lam j) (contentMatrix lam i) B A 1 bb aa sb sa za xb (by simp) (by simp)
  simp only [mul_neg,neg_mul,neg_inj] at right
  ext R T
  by_contra ne
  have nz : D R T ≠ 0 := by
    change (A*B*A-B*A*B) R T ≠ 0
    rw [Matrix.sub_apply]
    exact sub_ne_zero.mpr ne
  have rx := endpoint lam D R T i k nz left
  have rz := endpoint lam D R T k i nz right
  have tx := second_content_ne T i j k h g
  have ty := adjacent_content_ne T j k g
  have yx := adjacent_content_ne T i j h
  have p := triple lam A B weight i j k (Or.inl ⟨h,g⟩)
    (fun _ _ => support h) (fun _ _ => support g)
    (weight_eq i j h) (weight_eq j k g) T R rx rz tx (Ne.symm ty) yx
  have q := triple lam B A (fun a b => weight b a) k j i (Or.inr ⟨g,h⟩)
    (fun P Q e => (support g e).imp_right (flip_symm P Q j k).mp)
    (fun P Q e => (support h e).imp_right (flip_symm P Q i j).mp)
    (fun P Q e => weight_eq j k g P Q ((flip_symm P Q k j).mp e))
    (fun P Q e => weight_eq i j h P Q ((flip_symm P Q j i).mp e))
    T R rz rx (Ne.symm tx) yx (Ne.symm ty)
  apply ne
  change (A*B*A) R T = (B*A*B) R T
  rw [p,q]
  by_cases u : flipped T R i k
  · rw [if_pos u,if_pos ((flip_symm T R i k).mp u)]
    ring
  · rw [if_neg u,if_neg (mt (flip_symm T R k i).mp u)]

end NagataHigman.Seminormal
