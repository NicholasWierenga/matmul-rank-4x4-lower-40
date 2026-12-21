module

public import Commute
public import SecondKernel

@[expose] public section

/-! A rank-two evaluation always occurs on a projected chart. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}

namespace Corner
variable [IsAlgClosed K] (c : Corner a η J u)
include c

theorem eigen : ∃ x : V K, x ≠ 0 ∧ ∀ v, c.op v x ∈ Submodule.span K {x} := by
  obtain ⟨b,d,sl⟩ := c.basis
  obtain ⟨x,r,s,xn,he,hf⟩ := eigen_commuting (c.op b) (c.op d) (c.commute b d)
  refine ⟨x,xn,?_⟩
  intro v
  obtain ⟨p,q,t,rfl⟩ := sl.all v
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,c.unit,he,hf]
  have mem : x ∈ Submodule.span K {x} := Submodule.subset_span (Set.mem_singleton _)
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ mem)
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ mem)))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ mem))

theorem small : ∃ v, Independent u v ∧ finrank K (c.op v).range = 2 := by
  obtain ⟨x,xn,ev⟩ := c.eigen
  let L := c.op.flip x
  have sub : L.range ≤ Submodule.span K {x} := by rintro _ ⟨v,rfl⟩;exact ev v
  have lt := Submodule.finrank_mono sub
  rw [finrank_span_singleton xn] at lt
  have dim := L.finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at dim
  obtain ⟨v,hv,w,hw,ind⟩ := independent_in L.ker (by omega)
  obtain ⟨y,out,s,t,nz,he⟩ := second_kernel (c.op v) (c.op w) (c.commute _ _) (by simp [V])
    x xn (LinearMap.mem_ker.mp hv) (LinearMap.mem_ker.mp hw)
  let b := s • v + t • w
  have bn : b ≠ 0 := ind.combo _ _ nz
  have hx : c.op b x = 0 :=
    LinearMap.mem_ker.mp (L.ker.add_mem (L.ker.smul_mem s hv) (L.ker.smul_mem t hw))
  have hy : c.op b y = 0 := by
    unfold b
    rwa [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  have bi : Independent u b := by
    refine ⟨c.un,?_⟩
    intro h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
    rw [← hr,map_smul,LinearMap.smul_apply,c.unit] at hx
    have r0 := (smul_eq_zero.mp hx).resolve_right xn
    exact bn (by rw [← hr,r0,zero_smul])
  have sub : Submodule.span K {x} ⊔ Submodule.span K {y} ≤ (c.op b).ker :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
  have h := Submodule.finrank_mono sub
  rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton xn] at h
  have high := (c.op b).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at high
  exact ⟨b,bi,le_antisymm (by omega) (c.wide_op b bn)⟩

end Corner
end
end Five39
