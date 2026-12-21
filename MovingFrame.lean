module

public import ConicMotion

@[expose] public section

/-! A projective frame determines a matrix up to a common scalar.
Clearing denominators gives a polynomial of degree four. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]


def frame (x y z w : Three K) : Square3 K :=
  cols ((cols w y z).det • x) ((cols x w z).det • y) ((cols x y w).det • z)

omit [Fintype I] in
theorem frame_map (A : Square3 K) (x y z w : Three K) (a b c d : K) :
    frame (a • (A *ᵥ x)) (b • (A *ᵥ y)) (c • (A *ᵥ z)) (d • (A *ᵥ w)) =
      (a*b*c*d*A.det) • (A * frame x y z w) := by
  let r := a*b*c*d*A.det
  have scale (x y z : Three K) : r • cols x y z = cols (r • x) (r • y) (r • z) := by
    ext i j
    fin_cases j <;> simp [cols]
  unfold frame
  rw [cols_weight,cols_weight,cols_weight,cols_map A w,cols_map A x w,cols_map A x y w,
    det_mul,det_mul,det_mul,← cols_map A,scale]
  rw [mulVec_smul,mulVec_smul,mulVec_smul]
  simp only [r,smul_smul]
  congr 2 <;> ring

def interpolateRows (u v : I → Three K) (t : K) (i : I) := u i + t • v i

def frameFor (u : I → Three K) (i j k l : I) : Square3 K :=
  frame (u i) (u j) (u k) (u l)

omit [Fintype I] in
theorem frameFor_nz (u : I → Three K) (h : triples u) (i j k l : I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) :
    (frameFor u i j k l).det ≠ 0 := by
  unfold frameFor frame
  rw [cols_weight]
  exact mul_ne_zero (h _ _ _ ij ik jk) (mul_ne_zero
    (mul_ne_zero (h _ _ _ lj lk jk) (h _ _ _ li.symm ik lk))
    (h _ _ _ ij li.symm lj.symm))

omit [Fintype I] in
theorem move_on (u v : I → Three K) (S : Set I)
    (i j k l : I) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S)
    (hu : (frameFor u i j k l).det ≠ 0) (h : relates u v S) :
    ∀ a ∈ S, ∃ r : K, r ≠ 0 ∧
      (frameFor v i j k l * (frameFor u i j k l)⁻¹) *ᵥ u a = r • v a := by
  obtain ⟨A,hd,ha⟩ := h
  have scalar (m : I) (hm : m ∈ S) : ∃ c : K, c ≠ 0 ∧ v m = c • (A *ᵥ u m) := by
    obtain ⟨r,hn,e⟩ := ha m hm
    exact ⟨r⁻¹,inv_ne_zero hn,by rw [e,inv_smul_smul₀ hn]⟩
  obtain ⟨c1,h1,e1⟩ := scalar i hi
  obtain ⟨c2,h2,e2⟩ := scalar j hj
  obtain ⟨c3,h3,e3⟩ := scalar k hk
  obtain ⟨c4,h4,e4⟩ := scalar l hl
  let c := c1*c2*c3*c4*A.det
  have hn : c ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) hd
  have eq : frameFor v i j k l = c • (A * frameFor u i j k l) := by
    rw [frameFor,e1,e2,e3,e4,frame_map]
    rfl
  intro m hm
  obtain ⟨r,hr,er⟩ := ha m hm
  refine ⟨c*r,mul_ne_zero hn hr,?_⟩
  rw [eq,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),
    Matrix.mul_one,smul_mulVec,er,smul_smul]

theorem select_four (S : Set I) (h : 4 ≤ S.ncard) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, ∃ l ∈ S,
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := three_labels S (by omega)
  have le := (Set.ncard_insert_le i {j,k}).trans (Nat.add_le_add_right (Set.ncard_insert_le j {k}) 1)
  rw [Set.ncard_singleton] at le
  obtain ⟨l,hl,out⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (by omega : ({i,j,k} : Set I).ncard < S.ncard)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at out
  exact ⟨i,hi,j,hj,k,hk,l,hl,ij,ik,jk,out⟩

end
end Rank39
