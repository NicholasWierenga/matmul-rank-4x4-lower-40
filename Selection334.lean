module

public import Weight334
public import NoGraph334

@[expose] public section

/-! The diagonal contraction produces a nonempty selected set. A
zero off-diagonal contraction cannot have just one nonzero summand. -/
namespace Rank334.Six
open MMRank Matrix Module Rank344
open scoped Classical
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable {a : Alg K I} (s : Six a) (t : Six a.reflect) (A : Matrix (Fin 3) (Fin 3) K)

theorem step (hr : Fintype.card I = 26) (cov : s.Covers A)
    (r b : J) (act : s.Active t A r b) :
    Graph.Step (s.row t) (t.row s) (s.Active t A) r b := by
  intro i ib
  have ir : i ≠ r := fun e => ib (e.symm ▸ (s.inc t r b).mp (s.active_edge t A r b act))
  obtain ⟨y,yn,sep'⟩ := s.separate hr (t.row s b)ᶜ (Graph.three_compl (t.row_size s hr b))
    i (Finset.mem_compl.mpr ib)
  have sep (j) (hj : j ∉ t.row s b) (ne : j ≠ i) : s.b j ⬝ᵥ y = 0 :=
    sep' j (Finset.mem_compl.mpr hj) ne
  let W := s.weight t A r b y
  let T := Finset.univ.filter (fun k => ∃ l, l ∈ s.supp i ∧ l ∈ t.supp k ∧ W l ≠ 0)
  have witness (j : J) (hj : j ∉ t.row s b) (l : I) (hl : s.b j ⬝ᵥ W l ≠ 0) :
      l ∈ s.supp i ∧ ∃ k ∈ T, l ∈ t.supp k ∧ k ∈ s.row t j := by
    have ls := s.selected_row t A r b y cov i sep j hj l hl
    obtain ⟨k,lk⟩ := s.shared t hr i l ls
    have nw : W l ≠ 0 := fun z => hl (by rw [z,dotProduct_zero])
    exact ⟨ls,k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,ls,lk,nw⟩,lk,
      (s.weight_pair t A r b y l k lk nw j).mp hl⟩
  refine ⟨T,?_,?_,?_,?_⟩
  · obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ l, s.b i ⬝ᵥ W l ≠ 0 by
        rw [show W = s.weight t A r b y from rfl,s.weight_eq]
        exact mul_ne_zero (s.active_nonzero t A r b act) yn)
    obtain ⟨_,k,hk,_⟩ := witness i ib l hl
    exact ⟨k,hk⟩
  · intro k hk
    obtain ⟨l,hi,hk',hw⟩ := (Finset.mem_filter.mp hk).2
    exact Finset.mem_sdiff.mpr ⟨(s.meet t i k).mpr ⟨l,hi,hk'⟩,
      s.weight_off t A r b y l i k hi hk' hw ir⟩
  · intro k hk
    obtain ⟨l,hi,hk',hw⟩ := (Finset.mem_filter.mp hk).2
    exact ⟨l,hi,hk',(s.weight_nz t A r b y l hw).1⟩
  intro j jb ji k hk kj
  obtain ⟨l,li,lk,nw⟩ := (Finset.mem_filter.mp hk).2
  have nz := (s.weight_pair t A r b y l k lk nw j).mpr kj
  by_contra! none
  have eq : ∑ m, s.b j ⬝ᵥ W m = s.b j ⬝ᵥ W l := by
    apply Finset.sum_eq_single l
    · intro m _ ml
      by_contra mn
      obtain ⟨mi,k',inT,mk',jk'⟩ := witness j jb m mn
      have e : k' = k := Classical.byContradiction (fun ne => none k' inT ne jk')
      subst k'
      exact ml (s.unique t hr i k m l mi mk' li lk)
    simp
  apply nz
  change s.b j ⬝ᵥ W l = 0
  rw [← eq,show W = s.weight t A r b y from rfl,s.weight_eq,sep j jb ji,mul_zero]

include s t in
theorem impossible (hr : Fintype.card I = 26) : False := by
  obtain ⟨B,cov,l,hn⟩ := s.covered hr
  obtain ⟨i,hi⟩ := cov l hn
  obtain ⟨k,hk⟩ := s.shared t hr i l hi
  have col (j m) (act : s.Active t B j m) :
      Graph.Step (t.row s) (s.row t) (Function.swap (s.Active t B)) m j := by
    have flip := s.active_flip t B
    rw [flip]
    have e : t.Active s B.transpose m j := by rw [← flip];exact act
    exact t.step s B.transpose hr (s.covers_flip t B hr cov) m j e
  exact Graph.no_active (s.graph t hr) (s.active_edge t B) (s.step t B hr cov) col i k
    ⟨l,hi,hk,hn⟩

end
end Rank334.Six

#print axioms Rank334.Six.impossible
