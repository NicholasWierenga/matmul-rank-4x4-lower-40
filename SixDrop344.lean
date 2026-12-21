module

public import GoodSix344

@[expose] public section

/-! At a rank-two evaluation all maps killing the corresponding
plane occur. Thus a label whose first form vanishes here must
annihilate the whole evaluated column space. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {η : V K}

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

theorem full (n : Normal a η) (hz : finrank K (Z a η) = 6)
    (u : Three K) (un : u ≠ 0) (two : finrank K (blocked (B a η) u) = 2) :
    ((B a η).flip u).range = smallRows η (blocked (B a η) u) := by
  have nz := a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz
  have inj : Function.Injective ((B a η).flip u) := by
    intro x y h
    apply sub_eq_zero.mp
    apply Or.resolve_right _ un
    apply nz
    have e := congrArg (fun z => B a η z u) (show x - y + y = x by abel)
    change B a η x u = B a η y u at h
    change B a η (x - y + y) u = B a η x u at e
    rw [map_add,LinearMap.add_apply,h] at e
    apply LinearMap.ext
    intro v
    exact add_eq_right.mp (show B a η (x-y) u v + B a η y u v = B a η y u v from
      DFunLike.congr_fun e v)
  refine Submodule.eq_of_le_of_finrank_le (K:=K) (V:=V K →ₗ[K] coordinateHyperplane η)
    (S₁:=((B a η).flip u).range) (S₂:=smallRows η (blocked (B a η) u)) ?_ ?_
  · rintro _ ⟨z,rfl⟩
    rw [smallRows,Submodule.mem_iInf]
    intro x
    exact mem_blocked.mp x.property z
  rw [LinearMap.finrank_range_of_inj inj]
  apply (smallRows_dim η n.nonzero _).trans
  rw [two]
  exact hz.ge

theorem drop_read (n : Normal a η) (hz : finrank K (Z a η) = 6)
    (u : Three K) (un : u ≠ 0) (two : finrank K (blocked (B a η) u) = 2)
    (i : I) (zero : labelForm a η i u = 0) : readAt a η i u = 0 := by
  apply LinearMap.ext
  intro L
  have mem : L.comp (normalizedRead a η u) ∈ smallRows η (blocked (B a η) u) := by
    rw [smallRows,Submodule.mem_iInf]
    intro x
    have h : normalizedRead a η u x.val = 0 := by
      apply LinearMap.mem_ker.mp
      rw [normalized_kernel,response_kernel]
      exact x.property
    change L (normalizedRead a η u x.val) = 0
    rw [h,map_zero]
  obtain ⟨z,ez⟩ := (full n hz u un two).ge mem
  have eq : decode a η u L = realize a η z u := by
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
    apply LinearMap.ext
    intro x
    rw [vecMulLinear_apply,vecMulLinear_apply,decode_row]
    change _ = response a η u x z
    rw [response_val]
    exact congrArg Subtype.val (DFunLike.congr_fun ez.symm x)
  change a.toCoefficients.beta (decode a η u L) i = 0
  rw [eq,beta_realize,Pi.mul_apply,← label_eval,zero,zero_mul]

theorem drop_kill (n : Normal a η) (hz : finrank K (Z a η) = 6)
    (u : Three K) (un : u ≠ 0) (two : finrank K (blocked (B a η) u) = 2)
    (i : I) (zero : labelForm a η i u = 0) (f : Column a η) :
    a.V i *ᵥ arrow f u = 0 := by
  have read := drop_read n hz u un two i zero
  have le := Submodule.finrank_mono (read_zero read)
  have small : finrank K (normalizedRead a η u).ker = 2 := by
    rw [normalized_kernel,response_kernel]
    exact two
  have bound : finrank K (restrictedRows a η i).range ≤ 2 := le.trans_eq small
  have out : η ∉ (a.V i).mulVecLin.range := by
    intro h
    have onto := LinearMap.injective_iff_surjective.mp (n.regular i h)
    obtain ⟨g,hg,gn⟩ := (restrictedRows a η i).ker.ne_bot_iff.mp (by
      apply Submodule.one_le_finrank_iff.mp
      have sz := (restrictedRows a η i).finrank_range_add_finrank_ker
      have hf := hyper_dim η n.nonzero
      omega)
    obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ (show g.val ≠ 0 from fun e => gn (Subtype.ext e))
    obtain ⟨v,rfl⟩ := onto x
    rw [dotProduct_comm] at hx
    change g.val ⬝ᵥ (a.V i *ᵥ v) = 1 at hx
    rw [dotProduct_mulVec,show g.val ᵥ* a.V i = 0 from hg,zero_dotProduct] at hx
    exact zero_ne_one hx
  have span : a.V i *ᵥ arrow f u ∈ Submodule.span K {η} := by
    apply pair_span
    intro g
    rw [← read_pure,read,LinearMap.zero_apply]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp span
  by_cases cn : c = 0
  · rw [← hc,cn,zero_smul]
  exact (out (((a.V i).mulVecLin.range.smul_mem_iff cn).mp ⟨arrow f u,hc.symm⟩)).elim

end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.drop_kill
