module

public import NagataHigman.Proofs.Shapes
public import NagataHigman.Proofs.Restriction
public import NagataHigman.Proofs.JucysMurphy
public import NagataHigman.Proofs.Lemma31

@[expose] public section
noncomputable section
namespace NagataHigman.TwoBlock
open NagataHigman.Proofs Finset Matrix Equiv

inductive Deleted | horizontal | vertical deriving DecidableEq

def tailRows (n : ℕ) : Deleted → List ℕ
  | .horizontal => [n-2]
  | .vertical => [n-1,n-1]

def cells (n : ℕ) : Deleted → ℕ → ℕ → Prop
  | .horizontal, i, j => (i+1 < n ∧ j < n) ∨ (i+1 = n ∧ j+2 < n)
  | .vertical, i, j => (i+2 < n ∧ j < n) ∨ (i < n ∧ n ≤ i+2 ∧ j+1 < n)

def cornerContents : Deleted → List ℤ
  | .horizontal => [1,-2]
  | .vertical => [-1,2]

def scalar : Deleted → ℤ
  | .horizontal => 1
  | .vertical => -1

private def labelAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, i+1 => labelAt xs i

def IsDeleted {N : ℕ} (n : ℕ) (a : Deleted) (lam : Shape N) : Prop :=
  ∀ i j, (i, j) ∈ lam.diagram.cells ↔ cells n a i j

def parts (n : ℕ) (a : Deleted) : Multiset ℕ :=
  Multiset.replicate (n - (tailRows n a).length) n + (tailRows n a : Multiset ℕ)

private theorem sort_prefix (k n : ℕ) (s : Multiset ℕ) (w : List ℕ)
    (hs : s.sort (· ≥ ·) = w) (hle : ∀ x ∈ s, x ≤ n) :
    (Multiset.replicate k n + s).sort (· ≥ ·) = List.replicate k n ++ w := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.cons_add, Multiset.sort_cons, ih]
    · rfl
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact (Multiset.eq_of_mem_replicate hx).le
      · exact hle x hx

theorem parts_sort (n : ℕ) (a : Deleted) :
    (parts n a).sort (· ≥ ·) =
      List.replicate (n - (tailRows n a).length) n ++ tailRows n a := by
  apply sort_prefix
  · rw [Multiset.coe_sort]
    apply List.mergeSort_eq_self
    cases a <;> simp [tailRows, List.pairwise_cons] <;> omega
  · intro x hx
    cases a <;> simp [tailRows] at hx <;> omega

private theorem lookup_getElem (w : List ℕ) (i : ℕ) (hi : i < w.length) :
    w[i] = labelAt w i := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

private theorem lookup_append (w v : List ℕ) (i : ℕ) :
    labelAt (w ++ v) i =
      if i < w.length then labelAt w i else labelAt v (i - w.length) := by
  induction w generalizing i with
  | nil => simp [labelAt]
  | cons a w ih =>
    cases i with
    | zero => simp [labelAt]
    | succ i => simpa [labelAt] using ih i

private theorem lookup_replicate (k a i : ℕ) :
    labelAt (List.replicate k a) i = if i < k then a else 0 := by
  induction k generalizing i with
  | zero => simp [labelAt]
  | succ k ih =>
    cases i with
    | zero => simp [List.replicate_succ, labelAt]
    | succ i => simpa [labelAt, List.replicate_succ] using ih i

private theorem lookup_one (a i : ℕ) : labelAt [a] i = if i = 0 then a else 0 := by
  cases i <;> simp [labelAt]

private theorem lookup_two (a b i : ℕ) :
    labelAt [a, b] i = if i = 0 then a else if i = 1 then b else 0 := by
  cases i with
  | zero => simp [labelAt]
  | succ i => cases i <;> simp [labelAt]

private theorem row_membership {N : ℕ} (lam : Shape N) (k n : ℕ) (w : List ℕ)
    (hs : lam.parts.sort (· ≥ ·) = List.replicate k n ++ w) (i j : ℕ) :
    (i, j) ∈ lam.diagram.cells ↔
      i < k + w.length ∧ j < if i < k then n else labelAt w (i - k) := by
  rw [mem_cells_of_sort_eq hs]
  simp only [List.length_append, List.length_replicate]
  constructor
  · rintro ⟨hi, hj⟩
    rw [lookup_getElem, lookup_append, lookup_replicate] at hj
    simp only [List.length_replicate] at hj
    exact ⟨hi, by by_cases h : i < k <;> simpa [h] using hj⟩
  · rintro ⟨hi, hj⟩
    refine ⟨hi, ?_⟩
    rw [lookup_getElem, lookup_append, lookup_replicate]
    simp only [List.length_replicate]
    split_ifs with h <;> simpa [h] using hj

/-- Converts the ordinary partition description into the actual cell-set
description used to prove the corner-content table. -/
theorem isDeleted_of_parts {N : ℕ} (n : ℕ) (hn : 3 ≤ n) (a : Deleted)
    (lam : Shape N) (hp : lam.parts = parts n a) : IsDeleted n a lam := by
  intro i j
  have hs : lam.parts.sort (· ≥ ·) =
      List.replicate (n - (tailRows n a).length) n ++ tailRows n a := by
    rw [hp, parts_sort]
  rw [row_membership lam _ _ _ hs]
  cases a <;>
    simp only [tailRows, cells, List.length_cons, List.length_nil,
      lookup_one, lookup_two] <;>
    split_ifs <;> omega

private theorem card_two (s : Multiset ℕ) (h : s.card = 2) :
    ∃ a b, s = {a, b} := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    have hs : s.card = 1 := by simpa using h
    obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp hs
    exact ⟨a, b, by rw [hb]; rfl⟩

theorem deleted_parts_positive (n : ℕ) (hn : 3 ≤ n) (tag : Deleted) :
    ∀ x ∈ parts n tag, 0 < x := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · have he : x = n := Multiset.eq_of_mem_replicate hx
    omega
  · cases tag <;> simp [tailRows] at hx <;> omega

theorem deleted_parts_sum (n : ℕ) (hn : 3 ≤ n) (tag : Deleted) :
    (parts n tag).sum = n ^ 2 - 2 := by
  have hmul : 3 * n ≤ n * n := by nlinarith
  cases tag <;>
    simp [parts, tailRows, Multiset.sum_add,
      Multiset.sum_replicate, Nat.mul_sub_left_distrib,
      Nat.sub_mul, pow_two] <;> omega

/-- Explicit partitions supply all summands, including a zero component. -/
def deletedShape (n : ℕ) (hn : 3 ≤ n) (tag : Deleted) :
    Shape (n ^ 2 - 2) where
  parts := parts n tag
  parts_pos := fun {x} hx => deleted_parts_positive n hn tag x hx
  parts_sum := deleted_parts_sum n hn tag

theorem deletedShape_spec (n : ℕ) (hn : 3 ≤ n) (tag : Deleted) :
    IsDeleted n tag (deletedShape n hn tag) :=
  isDeleted_of_parts n hn tag _ rfl

theorem box_cases (n : ℕ) (hn : 3 ≤ n) (lam : Shape (n^2 - 2)) (hbox : lam.InBox n) :
    lam = deletedShape n hn .horizontal ∨ lam = deletedShape n hn .vertical := by
  classical
  obtain ⟨hsum, hle, hcount⟩ := box_count hbox
  let a := lam.parts.count n
  let rest := lam.parts.filter (· ≠ n)
  let b := rest.card
  have hsplit : lam.parts = Multiset.replicate a n + rest := parts_split lam.parts n
  have hs : a * n + rest.sum = n ^ 2 - 2 := hsum
  have hbnd : rest.sum ≤ b * (n - 1) := hle
  have hab : a + b ≤ n := hcount
  have hsub : n ^ 2 - 2 + 2 = n ^ 2 := Nat.sub_add_cancel (by nlinarith)
  have hprev2 : n - 2 + 2 = n := by omega
  have hprev : n - 1 + 1 = n := by omega
  have hbmul : b * (n - 1) ≤ b * n := Nat.mul_le_mul_left b (by omega)
  have hrows : a + b = n := by
    by_contra h
    have hlt : a + b ≤ n - 1 := by omega
    have hm := Nat.mul_le_mul_right n hlt
    nlinarith
  have hb : b ≤ 2 := by nlinarith
  have hmem : ∀ x ∈ rest, x < n := by
    intro x hx
    have hx' : x ∈ lam.parts ∧ x ≠ n := Multiset.mem_filter.mp hx
    have := le_of_mem_parts_inBox hbox hx'.1
    omega
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hr : rest = 0 := Multiset.card_eq_zero.mp h0
    have ha : a = n := by omega
    rw [hr, ha] at hs
    simp only [Multiset.sum_zero, add_zero] at hs
    nlinarith
  · obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp h1
    have ha : a = n - 1 := by omega
    have hsum' := hs
    rw [hp, ha] at hsum'
    simp only [Multiset.sum_singleton] at hsum'
    have hp' : p = n - 2 := by nlinarith
    left
    apply Nat.Partition.ext
    change lam.parts = parts n .horizontal
    simpa [parts, tailRows, ha, hp, hp'] using hsplit
  · obtain ⟨p, q, hpq⟩ := card_two rest h2
    have ha : a = n - 2 := by omega
    have hp : p < n := hmem p (by rw [hpq]; simp)
    have hq : q < n := hmem q (by rw [hpq]; simp)
    have hsum' := hs
    have hpair : rest = p ::ₘ ({q} : Multiset ℕ) := hpq
    rw [hpair, ha] at hsum'
    simp only [Multiset.sum_cons, Multiset.sum_singleton] at hsum'
    have ha' : n - 2 + 2 = n := by omega
    have hpqsum : p + q + 2 = 2 * n := by nlinarith
    have hp' : p = n - 1 := by omega
    have hq' : q = n - 1 := by omega
    right
    apply Nat.Partition.ext
    change lam.parts = parts n .vertical
    rw [ha, hpair, hp', hq'] at hsplit
    exact hsplit

theorem top_content_in_table {N : ℕ} (n : ℕ) (hn : 3 ≤ n)
    (a : Deleted) (lam : Shape N) (hshape : IsDeleted n a lam)
    (T : SYT lam) (top : Fin N) (htop : top.val + 1 = N) :
    T.content top ∈ cornerContents a := by
  have hm := T.pos_mem top
  obtain ⟨hd, hr⟩ := top_corner T top htop
  obtain ⟨⟨i, j⟩, hij⟩ : ∃ p, T.pos top = p := ⟨_, rfl⟩
  rw [hij] at hm hd hr
  dsimp only at hd hr
  rw [hshape] at hm hd hr
  simp only [SYT.content, hij]
  cases a <;> simp only [cells] at hm hd hr <;>
    simp [cornerContents] <;> omega

def cellContent (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) - (p.1 : ℤ)

def grid (n : ℕ) : Finset (ℕ × ℕ) := (Finset.range n).product (Finset.range n)

def holes (n : ℕ) : Deleted → Finset (ℕ × ℕ)
  | .horizontal => {(n-1,n-1),(n-1,n-2)}
  | .vertical => {(n-1,n-1),(n-2,n-1)}

theorem grid_content (n : ℕ) : ∑ p ∈ grid n, cellContent p = 0 := by
  have hs : (∑ p ∈ grid n, cellContent p) = ∑ p ∈ grid n, -cellContent p := by
    apply Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
    · intro p
      simp [grid, and_comm]
    · intro p hp
      simp [cellContent] <;> ring
  rw [Finset.sum_neg_distrib] at hs
  omega

theorem holes_subset (n : ℕ) (hn : 3 ≤ n) (a : Deleted) : holes n a ⊆ grid n := by
  cases a <;> simp [holes, grid, Finset.insert_subset_iff, Finset.singleton_subset_iff] <;> omega

theorem cells_eq_complement {N : ℕ} (n : ℕ) (hn : 3 ≤ n) (a : Deleted)
    (lam : Shape N) (hshape : IsDeleted n a lam) :
    lam.diagram.cells = grid n \ holes n a := by
  ext p
  rcases p with ⟨i, j⟩
  rw [hshape]
  have inside : (i,j) ∈ grid n ↔ i < n ∧ j < n := by simp [grid]
  rw [Finset.mem_sdiff, inside]
  cases a <;> simp [cells, holes] <;> omega

theorem holes_content (n : ℕ) (hn : 3 ≤ n) (a : Deleted) :
    ∑ p ∈ holes n a, cellContent p = -scalar a := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h1 : k + 3 - 1 = k + 2 := by omega
  have h2 : k + 3 - 2 = k + 1 := by omega
  cases a <;> norm_num [holes, scalar, cellContent, h1, h2, Prod.mk.injEq] <;> ring

/-- The content-sum column of the two shapes, computed from the actual cell set. -/
theorem deleted_content_sum {N : ℕ} (n : ℕ) (hn : 3 ≤ n) (a : Deleted)
    (lam : Shape N) (hshape : IsDeleted n a lam) :
    ∑ p ∈ lam.diagram.cells, cellContent p = scalar a := by
  have hsub := holes_subset n hn a
  have hd : Disjoint (grid n \ holes n a) (holes n a) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 hq
  have hu : (grid n \ holes n a) ∪ holes n a = grid n := by
    ext p
    by_cases hp : p ∈ holes n a
    · have hg := hsub hp
      simp [hp, hg]
    · simp [hp]
  have hs := Finset.sum_union (f := cellContent) hd
  rw [hu, grid_content, holes_content n hn a] at hs
  rw [cells_eq_complement n hn a lam hshape]
  omega

variable {F : Type*} [Field F] {N : ℕ}

/-- The sum of all transpositions, written as the sum of the JM elements. -/
def Z (F : Type*) [Field F] (N : ℕ) : GrpAlg F N := ∑ k : Fin N, jucysMurphy F k

theorem rho_Z (Y : YoungSystem F N) (lam : Shape N) :
    Y.rhoAlg lam (Z F N) = ((∑ p ∈ lam.diagram.cells, cellContent p : ℤ) : F) • 1 := by
  obtain ⟨b, hb⟩ := Y.youngBasis lam
  apply BasisUnits.ext_basis b
  intro T
  have eig (k : Fin N) : Y.rhoAlg lam (jucysMurphy F k) *ᵥ b T =
      (T.content k : F) • b T := hb T k
  simp only [Z, map_sum, Matrix.sum_mulVec, eig, Matrix.smul_mulVec, Matrix.one_mulVec]
  unfold cellContent
  rw [← Finset.sum_smul, ← Int.cast_sum, sum_content_eq T]

theorem Z_mul_block (Y : YoungSystem F N) (lam : Shape N) {f : GrpAlg F N}
    (hf : f ∈ Y.block lam) :
    Z F N * f = ((∑ p ∈ lam.diagram.cells, cellContent p : ℤ) : F) • f := by
  apply YoungSystem.ext_of_rhoAlg Y
  intro mu
  rw [map_mul, map_smul]
  by_cases hmu : mu = lam
  · subst mu
    rw [rho_Z, Matrix.smul_mul, Matrix.one_mul]
  · rw [(YoungSystem.mem_block_iff Y).mp hf mu hmu]
    simp

theorem Z_comm (Y : YoungSystem F N) (f : GrpAlg F N) : Z F N * f = f * Z F N := by
  apply YoungSystem.ext_of_rhoAlg Y
  intro lam
  rw [map_mul, map_mul, rho_Z]
  simp [Matrix.smul_mul, Matrix.mul_smul]

theorem sum_starElem (N : ℕ) :
    (∑ j : Fin N, starElem F j) = Z F N + Z F N := by
  classical
  have hsplit (i j : Fin N) :
      (if i ≠ j then perm F (swap i j) else 0) =
        (if i < j then perm F (swap i j) else 0) +
        (if j < i then perm F (swap i j) else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h,h.ne,h.not_gt]
    · simp
    · simp [h,Ne.symm h.ne,h.not_gt]
  simp only [starElem, Finset.sum_filter, hsplit, Finset.sum_add_distrib]
  have hZ : (∑ j : Fin N, ∑ i : Fin N,
      if i < j then perm F (swap i j) else 0) = Z F N := by
    simp only [Z, jucysMurphy, Finset.sum_filter]
  rw [hZ]
  congr 1
  rw [Finset.sum_comm]
  rw [← hZ]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Equiv.swap_comm j i]

theorem split_two_blocks (Y : YoungSystem F N) (la lb : Shape N)
    (f : GrpAlg F N) (hf : f ∈ Y.blockSum {lam | lam = la ∨ lam = lb}) :
    ∃ a b : GrpAlg F N, a ∈ Y.block la ∧ b ∈ Y.block lb ∧ f = a + b := by
  classical
  obtain ⟨a, ha, hpa⟩ := YoungSystem.exists_mem_block Y la (Y.rhoAlg la f)
  refine ⟨a, f - a, ha, ?_, by abel⟩
  apply (YoungSystem.mem_block_iff Y).mpr
  intro mu hmu
  rw [map_sub]
  by_cases he : mu = la
  · subst mu
    rw [hpa, sub_self]
  · rw [(YoungSystem.mem_block_iff Y).mp ha mu he,
      (YoungSystem.mem_blockSum_iff Y).mp hf mu (by simpa only [Set.mem_setOf_eq, not_or] using And.intro he hmu),
      sub_self]

end NagataHigman.TwoBlock
