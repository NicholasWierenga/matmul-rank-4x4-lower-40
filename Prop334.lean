module

public import Affine334

@[expose] public section

/-! Three coincidences on a projective line determine one scalar
multiple of the entire linear map. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

theorem common_scale (L : PencilSpace K) (A B : Col K →ₗ[K] W)
    (inj : ∀ D ∈ L.space, D ≠ 0 → A D ≠ 0)
    (D E F : Col K) (hd : D ∈ L.space) (he : E ∈ L.space) (hf : F ∈ L.space) (dn : D ≠ 0)
    (ed : E ∉ Submodule.span K {D}) (fd : F ∉ Submodule.span K {D})
    (fe : F ∉ Submodule.span K {E})
    (h1 : ∃ k : K, B D = k • A D)
    (h2 : ∃ k : K, B E = k • A E)
    (h3 : ∃ k : K, B F = k • A F) :
    ∃ k : K, ∀ H ∈ L.space, B H = k • A H := by
  obtain ⟨b,hb⟩ := h1
  obtain ⟨c,hc⟩ := h2
  obtain ⟨k,hk⟩ := h3
  have span := L.total D E hd dn he ed
  have rep (H : Col K) (h : H ∈ L.space) : ∃ r s : K, H = r • D + s • E := by
    rw [← span] at h
    obtain ⟨_,hr,_,hs,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hr
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hs
    exact ⟨r,s,rfl⟩
  obtain ⟨r,s,rs⟩ := rep F hf
  have rn : r ≠ 0 := by
    intro z
    rw [z,zero_smul,zero_add] at rs
    exact fe (Submodule.mem_span_singleton.mpr ⟨s,rs.symm⟩)
  have sn : s ≠ 0 := by
    intro z
    rw [z,zero_smul,add_zero] at rs
    exact fd (Submodule.mem_span_singleton.mpr ⟨r,rs.symm⟩)
  let U := r*(b-k)
  let V := s*(c-k)
  have eq : U • D + V • E = 0 := by
    by_contra ne
    apply inj _ (L.space.add_mem (L.space.smul_mem U hd) (L.space.smul_mem V he)) ne
    rw [rs,map_add,map_smul,map_smul,map_add,map_smul,map_smul,hb,hc] at hk
    rw [map_add,map_smul,map_smul]
    unfold U V
    rw [mul_smul,mul_smul,sub_smul,sub_smul,smul_sub,smul_sub,sub_add_sub_comm,hk,
      smul_add,smul_comm r k,smul_comm s k,sub_self]
  have v : V = 0 := by
    by_contra nz
    apply ed
    apply (Submodule.smul_mem_iff _ nz).mp
    rw [eq_neg_of_add_eq_zero_right eq]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
  rw [v,zero_smul,add_zero] at eq
  have u : U = 0 := (smul_eq_zero.mp eq).resolve_right dn
  have bk : b = k := sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_left rn)
  have ck : c = k := sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left sn)
  refine ⟨k,?_⟩
  intro H h
  obtain ⟨l,m,hm⟩ := rep H h
  rw [hm,map_add,map_smul,map_smul,map_add,map_smul,map_smul,hb,hc,bk,ck,
    smul_add,smul_comm l k,smul_comm m k]

end
end Rank334

#print axioms Rank334.common_scale
