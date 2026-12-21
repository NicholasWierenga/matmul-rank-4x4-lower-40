module

public import DirectionLift40

@[expose] public section

/-! On the two-dimensional space of directions annihilating a firm
row, four evaluations force the same representing vector. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

variable {B : Submodule K (Chart K)} {u v α β : P3 K} {s t : V K}
variable {A : P3 K →ₗ[K] Chart K}

def DenseRep (B : Submodule K (Chart K)) (A : P3 K →ₗ[K] Chart K) : Prop :=
  ∀ T : Set (P3 K), OpenLine K T → T.Nonempty → ∃ γ ∈ T, ∃ s, γ ∈ represents B A s

theorem difference {r : V K} (a : α ∈ represents B A s) (b : β ∈ represents B A t)
    (e : α + β ∈ represents B A r) :
    vecMulVec α (s-r) + vecMulVec β (t-r) ∈ B := by
  have h := B.sub_mem (rep_iff.mp e) (B.add_mem (rep_iff.mp a) (rep_iff.mp b))
  rw [map_add,add_vecMulVec] at h
  rw [vecMulVec_sub,vecMulVec_sub]
  convert h using 1
  abel

theorem Firm.compare [CharZero K] (h : Firm B u) (dense : DenseRep B A)
    (k : u ⬝ᵥ α = 0) (l : u ⬝ᵥ β = 0) (an : α ≠ 0) (bn : β ≠ 0)
    (a : α ∈ represents B A s) (b : β ∈ represents B A t) : s = t := by
  by_cases out : β ∈ Submodule.span K {α}
  · exact h.unique l bn (((Submodule.span_singleton_le_iff_mem _ _).mpr a) out) b
  by_cases out' : α ∈ Submodule.span K {β}
  · exact h.unique k an a (((Submodule.span_singleton_le_iff_mem _ _).mpr b) out')
  obtain ⟨x,xβ,xα⟩ := separate3 out'
  obtain ⟨y,yα,yβ⟩ := separate3 out
  obtain ⟨r,p⟩ := extend_line A B dense h (α:=α+β) (by rw [dotProduct_add,k,l,add_zero])
  obtain ⟨w,m⟩ := extend_line A B dense h (α:=α+ -β) (by rw [dotProduct_add,dotProduct_neg,k,l,neg_zero,add_zero])
  let X := vecMulVec α (s-r) + vecMulVec β (t-r)
  let Y := vecMulVec α (s-w) + vecMulVec (-β) (t-w)
  have hX : X ∈ B := difference a b p
  have hY : Y ∈ B := difference a ((represents B A t).neg_mem b) m
  have ux : u ᵥ* X = 0 := by
    simp only [X,vecMul_add,vecMul_vecMulVec,k,l,zero_smul,add_zero]
  have uy : u ᵥ* Y = 0 := by
    simp only [Y,vecMul_add,vecMul_vecMulVec,k,l,dotProduct_neg,neg_zero,zero_smul,add_zero]
  have xx : x ᵥ* X = s-r := by
    simp [X,vecMul_add,vecMul_vecMulVec,xα,xβ]
  have yx : y ᵥ* X = t-r := by
    simp [X,vecMul_add,vecMul_vecMulVec,yα,yβ]
  by_cases xn : X = 0
  · rw [xn,vecMul_zero] at xx yx
    exact (sub_eq_zero.mp xx.symm).trans (sub_eq_zero.mp yx.symm).symm
  obtain ⟨c,hc⟩ := h.mult hX ux xn hY uy
  have xy : s-w = c • (s-r) := by
    have e := congrArg (fun Z => x ᵥ* Z) hc
    rw [vecMul_smul,xx] at e
    simpa only [Y,vecMul_add,vecMul_vecMulVec,dotProduct_neg,xα,xβ,one_smul,neg_zero,zero_smul,add_zero] using e
  have yy : -(t-w) = c • (t-r) := by
    have e := congrArg (fun Z => y ᵥ* Z) hc
    rw [vecMul_smul,yx] at e
    simpa only [Y,vecMul_add,vecMul_vecMulVec,dotProduct_neg,yα,yβ,neg_smul,one_smul,zero_smul,zero_add] using e
  let z := (1-c) • x - (1+c) • y
  have kill : z ᵥ* X = 0 := by
    rw [show z = _ from rfl,sub_vecMul,smul_vecMul,smul_vecMul,xx,yx,
      sub_smul,add_smul,one_smul,one_smul,← xy,← yy]
    abel
  have ker : Submodule.span K {u} = X.vecMulLinear.ker := by
    refine Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ux) ?_
    have hi := h.rk _ hX ux xn
    have dim := X.vecMulLinear.finrank_range_add_finrank_ker
    rw [show finrank K (P3 K) = 3 by simp [P3]] at dim
    rw [finrank_span_singleton h.nz]
    exact (show finrank K X.vecMulLinear.ker ≤ 1 by omega)
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp (ker.ge (show z ∈ X.vecMulLinear.ker from kill))
  have za : (1:K)-c = 0 := by
    have eq := congrArg (fun t => t ⬝ᵥ α) hd
    simpa [z,sub_dotProduct,smul_dotProduct,k,xα,yα] using eq.symm
  have zb : (1:K)+c = 0 := by
    have eq := congrArg (fun t => t ⬝ᵥ β) hd
    change (d • u) ⬝ᵥ β = z ⬝ᵥ β at eq
    rw [show z = _ from rfl,smul_dotProduct,l,smul_zero,sub_dotProduct,smul_dotProduct,smul_dotProduct,xβ,yβ,
      smul_zero,smul_eq_mul,mul_one] at eq
    exact sub_eq_zero.mp eq.symm |>.symm
  rw [← sub_eq_zero.mp za] at zb
  have nn : (1:K)+1 ≠ 0 := by norm_num
  exact False.elim (nn zb)

end Glue
end
end Length39.Small


namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

variable {B : Submodule K (Chart K)} {u v α β : P3 K} {s t : V K}
variable {A : P3 K →ₗ[K] Chart K}

theorem hyperplane_size {u : P3 K} (n : u ≠ 0) : finrank K (coordinateHyperplane u) = 2 := by
  have e := finrank_coordinateHyperplane_add_one u n
  rw [Fintype.card_fin] at e
  omega

theorem Firm.uniform [CharZero K] (h : Firm B u) (dense : DenseRep B A) :
    ∃ s, coordinateHyperplane u ≤ represents B A s := by
  obtain ⟨x,hx,xn⟩ := (coordinateHyperplane u).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by rw [hyperplane_size h.nz];decide))
  obtain ⟨s,m⟩ := extend_line A B dense h hx
  refine ⟨s,?_⟩
  intro y hy
  by_cases yn : y = 0
  · rw [yn];exact Submodule.zero_mem _
  obtain ⟨t,k⟩ := extend_line A B dense h hy
  rwa [h.compare dense hx hy xn yn m k]

theorem span_both {u v : P3 K} (un : u ≠ 0) (vn : v ≠ 0)
    (out : v ∉ Submodule.span K {u}) :
    coordinateHyperplane u ⊔ coordinateHyperplane v = ⊤ ∧
      ∃ x : P3 K, u ⬝ᵥ x = 0 ∧ v ⬝ᵥ x = 0 ∧ x ≠ 0 := by
  obtain ⟨x,xu,xv⟩ := separate3 out
  have lt : coordinateHyperplane v < coordinateHyperplane u ⊔ coordinateHyperplane v := by
    refine lt_of_le_not_ge le_sup_right ?_
    intro le
    have bad : v ⬝ᵥ x = 0 := (show coordinateHyperplane u ≤ coordinateHyperplane v from le_sup_left.trans le)
      (show x ∈ coordinateHyperplane u from (dotProduct_comm _ _).trans xu)
    rw [dotProduct_comm,xv] at bad
    exact one_ne_zero bad
  have d := Submodule.finrank_lt_finrank_of_lt lt
  have hi := (coordinateHyperplane u ⊔ coordinateHyperplane v : Submodule K _).finrank_le
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (coordinateHyperplane u) (coordinateHyperplane v)
  rw [hyperplane_size vn] at d
  rw [show finrank K (P3 K) = 3 by simp [P3]] at hi
  rw [hyperplane_size un,hyperplane_size vn] at eq
  obtain ⟨y,⟨hy,ky⟩,ny⟩ := (coordinateHyperplane u ⊓ coordinateHyperplane v : Submodule K _).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  refine ⟨Submodule.eq_top_of_finrank_eq ?_,y,hy,ky,ny⟩
  rw [show finrank K (P3 K) = 3 by simp [P3]]
  exact le_antisymm hi (Nat.succ_le_of_lt d)

theorem common_row [CharZero K] [IsAlgClosed K] (G : Low a η J R f)
    (rect : RectBound K 3 33) (dense : DenseRep (projected a η J) A) :
    ∃ s, ∀ α, A α - vecMulVec α s ∈ projected a η J := by
  obtain ⟨u,_,h⟩ := firm_on G rect Set.univ (by intro x hx y;simp) Set.univ_nonempty
  obtain ⟨s,m⟩ := h.uniform dense
  have ne : {v : P3 K | v ∉ Submodule.span K {u}}.Nonempty := by
    by_contra empty
    have all (v : P3 K) : v ∈ Submodule.span K {u} := by_contra (fun h => empty ⟨v,h⟩)
    have eq : Submodule.span K {u} = ⊤ := top_unique (fun v _ => all v)
    have d := finrank_span_singleton (K:=K) h.nz
    rw [eq,finrank_top,show finrank K (P3 K) = 3 by simp [P3]] at d
    contradiction
  obtain ⟨v,out,k⟩ := firm_on G rect _ (outside_open _) ne
  obtain ⟨t,n⟩ := k.uniform dense
  obtain ⟨big,x,hx,kx,nx⟩ := span_both h.nz k.nz out
  have eq := h.unique hx nx (m hx) (n kx)
  subst t
  refine ⟨s,fun α => rep_iff.mp ?_⟩
  apply (sup_le m n)
  rw [big]
  trivial

end Glue
end
end Length39.Small

#print axioms Length39.Small.Glue.common_row
