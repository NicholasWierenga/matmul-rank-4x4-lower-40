module

public import SixDrop344

@[expose] public section

/-! A whole plane of rank-two evaluations would impose joint
symmetry on every test restricted to that plane. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {η : V K}

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

theorem no_flat (n : Normal a η) (hz : finrank K (Z a η) = 6)
    (H : Submodule K (Three K)) (dh : 2 ≤ finrank K H)
    (same : ∀ u ∈ H, u ≠ 0 → finrank K (blocked (B a η) u) = 2) : False := by
  obtain ⟨v,hv,vn⟩ := H.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have out : ¬ H ≤ Submodule.span K {v} := by
    intro h
    have d := Submodule.finrank_mono h
    rw [finrank_span_singleton vn] at d
    omega
  obtain ⟨u,hu,un⟩ := Set.not_subset.mp out
  obtain ⟨l,ln,ker⟩ := Submodule.exists_le_ker_of_notMem un
  have off : l v = 0 := ker (Submodule.mem_span_singleton_self _)
  have live : (normalizedRead a η v).ker ≠ ⊤ := by
    intro eq
    have d : finrank K (normalizedRead a η v).ker = 2 := by
      rw [normalized_kernel,response_kernel]
      exact same v hv vn
    rw [eq,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
    omega
  obtain ⟨x,_,xn⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr live)
  obtain ⟨f,fn,_⟩ := Submodule.exists_le_ker_of_notMem
    (show normalizedRead a η v x ∉ (⊥ : Submodule K (planeValues a η)) from xn)
  let C := rowLinearEquiv.symm (l.smulRight x)
  have sym : (u ᵥ* C) ⬝ᵥ arrow f v = (v ᵥ* C) ⬝ᵥ arrow f u := by
    apply smul_left_injective K n.nonzero
    dsimp only
    rw [identity a,identity a]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul,mul_smul]
    congr 1
    let t := (labelForm a η i u) • v - (labelForm a η i v) • u
    have ht : t ∈ H := H.sub_mem (H.smul_mem _ hv) (H.smul_mem _ hu)
    have e : a.V i *ᵥ arrow f t = 0 := by
      by_cases tn : t = 0
      · rw [tn,map_zero,mulVec_zero]
      apply drop_kill n hz t tn (same t ht tn) i _ f
      unfold t
      rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
    unfold t at e
    rw [map_sub,map_smul,map_smul,mulVec_sub,mulVec_smul,mulVec_smul,sub_eq_zero] at e
    exact e
  have act (q : Three K) : q ᵥ* C = l q • x := by
    have e := rowLinearEquiv.apply_symm_apply (l.smulRight x)
    rw [rowLinearEquiv_apply] at e
    exact DFunLike.congr_fun e q
  rw [act,act,off,zero_smul,zero_dotProduct,smul_dotProduct,arrow_val] at sym
  exact (smul_ne_zero ln fn) sym

end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.no_flat
