module

public import Anchor
public import OperatorField
public import Centralizer

@[expose] public section

/-! Scalar or vector identities on the incident hyperplanes
extend by addition in each argument. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

omit [Fintype I] in
theorem split_rows (out : g ∉ Submodule.span K {f}) (x : V K) :
    ∃ y z, f ⬝ᵥ y = 0 ∧ g ⬝ᵥ z = 0 ∧ y+z=x := by
  obtain ⟨v,nz,hv⟩ := separate_row _ _ out
  have h : f ⬝ᵥ v = 0 := hv _ (Submodule.subset_span (Set.mem_singleton _))
  let c := (g ⬝ᵥ x)/(g ⬝ᵥ v)
  refine ⟨c • v,x-c • v,?_,?_,add_sub_cancel _ _⟩
  · rw [dotProduct_smul,h,smul_zero]
  · unfold c
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]

def Here (S : Set (V K)) (r f : V K) := f ∈ S ∧ f ⬝ᵥ r = 0

namespace Anchor
variable (A : Anchor a η r S) [Infinite K]
include A

theorem over (f : V K) (hf : Here S r f) (v : V K) (hv : f ⬝ᵥ v = 0) :
    ∃ g, Here S r g ∧ g ∉ Submodule.span K {f} ∧ g ⬝ᵥ v = 0 := by
  by_cases vn : v = 0
  · obtain ⟨g,hg,out,h,_⟩ := second_center A.win hf.1 r r A.rn A.rn hf.2 hf.2
    exact ⟨g,⟨hg,h⟩,out,by rw [vn,dotProduct_zero]⟩
  obtain ⟨g,hg,out,h,hv⟩ := second_center A.win hf.1 r v A.rn vn hf.2 hv
  exact ⟨g,⟨hg,h⟩,out,hv⟩

theorem split (x : V K) :
    ∃ f g y z, Here S r f ∧ Here S r g ∧ f ⬝ᵥ y = 0 ∧ g ⬝ᵥ z = 0 ∧ y+z=x := by
  obtain ⟨f,h,rf⟩ := A.live
  obtain ⟨g,hg,out,_⟩ := A.over f ⟨h,rf⟩ r rf
  obtain ⟨y,z,hy,hz,e⟩ := split_rows out x
  exact ⟨f,g,y,z,⟨h,rf⟩,hg,hy,hz,e⟩

theorem bilinear_fill (P : V K → V K → Prop)
    (addl : ∀ u v w, P u w → P v w → P (u+v) w)
    (addr : ∀ u v w, P u v → P u w → P u (v+w))
    (local' : ∀ f, Here S r f → ∀ u v, f ⬝ᵥ u = 0 → f ⬝ᵥ v = 0 → P u v)
    (x y : V K) : P x y := by
  have all (f : V K) (hf : Here S r f) (u : V K) (hu : f ⬝ᵥ u = 0) : P u y := by
    obtain ⟨g,hg,out,h⟩ := A.over f hf u hu
    obtain ⟨v,w,hv,hw,e⟩ := split_rows out y
    rw [← e]
    exact addr _ _ _ (local' _ hf _ _ hu hv) (local' _ hg _ _ h hw)
  obtain ⟨f,g,u,v,hf,hg,hu,hv,e⟩ := A.split x
  rw [← e]
  exact addl _ _ _ (all _ hf _ hu) (all _ hg _ hv)

end Anchor
end
end Five39
