module

public import CubicNormal40
public import SecondAll40

@[expose] public section

/-! The evaluation of a symmetric family at the constant
polynomial is injective. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}

variable {g q : K[X]}

namespace Model5
variable [IsAlgClosed K] (A : Model5 a η S g q)
include A


abbrev oneVec : V K := A.model.P.symm ⟨1,hom.mpr (by simp)⟩

abbrev baseMatrix : M4 K := (A.model.C ⟨q,A.small⟩).val

omit [IsAlgClosed K] in
theorem one : A.cubics A.oneVec = 1 := congrArg Subtype.val (A.model.P.apply_symm_apply _)

theorem short_kernel (u : V K) (zero : u ᵥ* A.baseMatrix = 0) :
    u ∈ Submodule.span K {A.oneVec} := by
  have small : A.cubics u ∈ H K 3 := (A.model.P u).property
  have z : A.model.L (A.cubics u*q) = 0 :=
    (A.model.read u ⟨q,A.small⟩).symm.trans zero
  obtain ⟨c,hc⟩ := A.scalar (A.reduced _)
    ((A.remainder (Forms.mul (n:=3) (m:=4) small A.small)).trans z)
  have eq : A.cubics u = C c := by
    by_contra bad
    apply A.faithful ((H K 3).sub_mem small (show C c ∈ H K 3 from hom.mpr (by simp)))
      (sub_ne_zero.mpr bad)
    rw [sub_mul,C_mul',← hc]
    have d := modByMonic_add_div (A.cubics u*q) g
    exact ⟨_,sub_eq_iff_eq_add.mpr ((add_comm _ _).trans d).symm⟩
  refine Submodule.mem_span_singleton.mpr ⟨c,A.model.P.injective (Subtype.ext ?_)⟩
  change A.cubics (c • A.oneVec) = A.cubics u
  rw [map_smul,A.one,eq,← C_mul',mul_one]

theorem base_rank : 3 ≤ finrank K A.baseMatrix.vecMulLinear.range := by
  have sub : A.baseMatrix.vecMulLinear.ker ≤ Submodule.span K {A.oneVec} := fun x => A.short_kernel x
  have one := Submodule.finrank_mono sub
  have en : A.oneVec ≠ 0 := fun h => zero_ne_one ((map_zero A.cubics).symm.trans (h ▸ A.one))
  rw [finrank_span_singleton en] at one
  have size := A.baseMatrix.vecMulLinear.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at size
  omega

theorem singleton {T : M4 K} (hT : T ∈ Rank344.Phys a η) (zero : A.oneVec ᵥ* T = 0) :
    T ∈ Submodule.span K {A.baseMatrix} := by
  obtain ⟨w,hw⟩ := A.model.C.surjective ⟨T,hT⟩
  have h := A.model.read A.oneVec w
  rw [show (A.model.C w).val = T from congrArg Subtype.val hw,zero,
    show (A.model.P A.oneVec).val = 1 from A.one,one_mul] at h
  obtain ⟨c,eq⟩ := A.scalar w.property h.symm
  have e : w = c • (⟨q,A.small⟩ : J K 4) := Subtype.ext eq
  rw [e,map_smul] at hw
  exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hw⟩

theorem unique {Y : V K →ₗ[K] M4 K} (hy : Y ∈ prolong (Rank344.Phys a η))
    (zero : Y A.oneVec = 0) : Y = 0 := by
  obtain ⟨hm,eq⟩ := mem_prolong.mp hy
  have all (v) : Y v ∈ Submodule.span K {A.baseMatrix} :=
    A.singleton (hm _) (by rw [eq,zero,vecMul_zero])
  apply LinearMap.ext
  intro v
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (all v)
  by_cases nc : c = 0
  · rw [← hc,nc,zero_smul];rfl
  let w := v ᵥ* A.baseMatrix
  have sub : A.baseMatrix.vecMulLinear.range ≤ Submodule.span K {w} := by
    rintro _ ⟨u,rfl⟩
    apply (Submodule.smul_mem_iff _ nc).mp
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp (all u)
    exact Submodule.mem_span_singleton.mpr ⟨d,by
      change d • (v ᵥ* A.baseMatrix) = c • (u ᵥ* A.baseMatrix)
      rw [← vecMul_smul,← vecMul_smul,hd,hc,eq]⟩
  have bad := A.base_rank.trans (Submodule.finrank_mono sub)
  by_cases wn : w = 0
  · rw [wn,Submodule.span_zero_singleton,finrank_bot] at bad; contradiction
  rw [finrank_span_singleton wn] at bad
  contradiction

theorem cost : finrank K (prolong (Rank344.Phys a η)) ≤ 5 := by
  let E := Rank344.Phys a η
  let F := ((LinearMap.applyₗ A.oneVec : (V K →ₗ[K] M4 K) →ₗ[K] M4 K).domRestrict
    (prolong E)).codRestrict E (fun Y => (mem_prolong.mp Y.property).1 _)
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro Y e
    exact Subtype.ext (A.unique Y.property (congrArg Subtype.val e))
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq
    ((Rank344.dim_phys a η).trans A.toPent.toEvent.e)

theorem ten : finrank K (Second.space a η) ≤ 10 := by
  have hi := Second.space_bound a η A.base.win.prep.hη A.base.size
  unfold Second.Phys at hi
  rw [A.toPent.toEvent.e,A.toPent.toEvent.d] at hi
  have small := A.cost
  omega

end Model5

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Model5.ten
