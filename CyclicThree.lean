module

public import TransposePencil

@[expose] public section

/-! A cyclic vector in dimension three. -/
namespace Square39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K : Type*} [Field K]

theorem cyclic_span (A : End K (P3 K)) (p : P3 K)
    (cyclic : ∀ F : Submodule K (P3 K), p ∈ F → (∀ v ∈ F, A v ∈ F) → F = ⊤) :
    ∀ v : P3 K, ∃ a b c : K, v = a • p + b • (A p) + c • (A (A p)) := by
  have dim : finrank K (P3 K) = 3 := by simp [P3]
  have pn : p ≠ 0 := by
    intro h
    have ht := cyclic ⊥ (by rw [h];exact Submodule.zero_mem _)
      (by intro v hv; rw [show v = 0 from hv,map_zero];exact Submodule.zero_mem _)
    have he := congrArg (fun S : Submodule K (P3 K) => finrank K S) ht
    simp only [finrank_bot,finrank_top,dim] at he
    omega
  let X := Submodule.span K {p}
  have px : p ∈ X := Submodule.subset_span (by simp)
  have dx : finrank K X = 1 := finrank_span_singleton pn
  have out : A p ∉ X := by
    intro h
    have ht := cyclic X px (by
      intro v hv
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_smul]
      exact X.smul_mem _ h)
    rw [ht,finrank_top,dim] at dx
    omega
  let Y := X ⊔ Submodule.span K {A p}
  have py : p ∈ Y := Submodule.mem_sup_left px
  have ay : A p ∈ Y := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have dy : finrank K Y = 2 := by
    unfold Y
    rw [Submodule.finrank_sup_span_singleton out,dx]
  have out' : A (A p) ∉ Y := by
    intro h
    have ht := cyclic Y py (by
      intro v hv
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_add,map_smul,map_smul]
      exact Y.add_mem (Y.smul_mem _ ay) (Y.smul_mem _ h))
    rw [ht,finrank_top,dim] at dy
    omega
  have top : Y ⊔ Submodule.span K {A (A p)} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton out',dy,dim]
  intro v
  have hv : v ∈ Y ⊔ Submodule.span K {A (A p)} := by rw [top]; exact Submodule.mem_top
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨w,hw,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨a,b,c,rfl⟩

end
end Square39
