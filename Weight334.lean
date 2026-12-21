module

public import Overlap334

@[expose] public section

/-! For the two first directions of an active edge, evaluate A
between them in the matrix identity. Separate a nonneighbor row
using a dual column. Any nonzero term in another nonneighbor test
must still be supported on the separated row. -/
namespace Rank334.Six
open MMRank Matrix Module Rank344
open scoped Classical
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Alg K I} (s : Six a) (t : Six a.reflect) (A : Matrix (Fin 3) (Fin 3) K)
    (r b : J) (y : S K)

def weight (l : I) : S K :=
  (a.toCoefficients.alpha A l * a.toCoefficients.beta (vecMulVec y (t.p b)) l) •
    (a.W l *ᵥ s.p r)

theorem weight_eq (j : J) :
    (∑ l, s.b j ⬝ᵥ s.weight t A r b y l) =
    (t.p b ⬝ᵥ (A *ᵥ s.p r)) * (s.b j ⬝ᵥ y) := by
  have h := congrArg (fun W : Test K => s.b j ⬝ᵥ (W *ᵥ s.p r))
    (a.exact_formula A (vecMulVec y (t.p b)))
  change s.b j ⬝ᵥ ((vecMulVec y (t.p b) * A) *ᵥ s.p r) =
    s.b j ⬝ᵥ ((∑ l, (a.toCoefficients.alpha A l *
      a.toCoefficients.beta (vecMulVec y (t.p b)) l) • a.W l) *ᵥ s.p r) at h
  rw [← mulVec_mulVec,vecMulVec_mulVec] at h
  simp only [sum_mulVec,smul_mulVec,dotProduct_sum] at h
  refine h.symm.trans ?_
  simp only [dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change s.b j i * (y i * (t.p b ⬝ᵥ A *ᵥ s.p r)) = (t.p b ⬝ᵥ A *ᵥ s.p r) * (s.b j i * y i)
  ring

theorem weight_nz (l : I) (h : s.weight t A r b y l ≠ 0) :
    a.toCoefficients.alpha A l ≠ 0 ∧
    (t.p b ᵥ* a.V l) ⬝ᵥ y ≠ 0 ∧ a.W l *ᵥ s.p r ≠ 0 := by
  unfold weight at h
  have e := smul_ne_zero_iff.mp h
  have g := mul_ne_zero_iff.mp e.1
  refine ⟨g.1,?_,e.2⟩
  have q : trace (a.V l * vecMulVec y (t.p b)) ≠ 0 := g.2
  rwa [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec] at q

theorem weight_col (l : I) (k : J) (hk : l ∈ t.supp k) :
    s.weight t A r b y l ∈ Submodule.span K {t.b k} :=
  Submodule.smul_mem _ _ (t.out_col k l hk _)

theorem weight_pair (l : I) (k : J) (hk : l ∈ t.supp k)
    (hl : s.weight t A r b y l ≠ 0) (j : J) :
    s.b j ⬝ᵥ s.weight t A r b y l ≠ 0 ↔ k ∈ s.row t j := by
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp (s.weight_col t A r b y l k hk)
  have cn : c ≠ 0 := fun h => hl (e.symm.trans (by rw [h,zero_smul]))
  rw [← e,dotProduct_smul,smul_eq_mul,mul_ne_zero_iff,and_iff_right cn,s.adj]

theorem weight_off (l : I) (i k : J) (hi : l ∈ s.supp i) (hk : l ∈ t.supp k)
    (hl : s.weight t A r b y l ≠ 0) (ne : i ≠ r) : k ∉ s.row t r := by
  intro kr
  have nz := (s.weight_pair t A r b y l k hk hl r).mpr kr
  apply Set.disjoint_left.mp (s.dis i r ne) hi
  change trace (a.W l * vecMulVec (s.p r) (s.b r)) ≠ 0
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  intro zero
  apply nz
  rw [weight,dotProduct_smul,zero,smul_zero]

theorem selected_row (cov : s.Covers A) (i : J)
    (sep : ∀ m ∉ t.row s b, m ≠ i → s.b m ⬝ᵥ y = 0)
    (j : J) (hj : j ∉ t.row s b) (l : I) (hl : s.b j ⬝ᵥ s.weight t A r b y l ≠ 0) :
    l ∈ s.supp i := by
  have nw : s.weight t A r b y l ≠ 0 := fun z => hl (by rw [z,dotProduct_zero])
  obtain ⟨an,vn,_⟩ := s.weight_nz t A r b y l nw
  obtain ⟨m,hm⟩ := cov l an
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp (s.out_row m l hm (t.p b))
  rw [← eq,smul_dotProduct,smul_eq_mul] at vn
  obtain ⟨cn,mn⟩ := mul_ne_zero_iff.mp vn
  have mb : m ∉ t.row s b := by
    intro hit
    have lt : l ∈ t.supp b := by
      change a.reflect.toCoefficients.gamma (t.t b).test l ≠ 0
      rw [← beta_test]
      change trace (a.V l * vecMulVec (t.b b) (t.p b)) ≠ 0
      rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec,← eq,smul_dotProduct,
        smul_eq_mul]
      exact mul_ne_zero cn ((s.adj t m b).mp ((s.inc t m b).mpr hit))
    exact hj ((s.inc t j b).mp ((s.weight_pair t A r b y l b lt nw j).mp hl))
  have mi : m = i := Classical.byContradiction fun ne => mn (sep m mb ne)
  exact mi ▸ hm

end
end Rank334.Six

#print axioms Rank334.Six.weight_eq
#print axioms Rank334.Six.selected_row
