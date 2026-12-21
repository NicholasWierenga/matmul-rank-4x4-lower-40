module

public import CrossDirection344
public import PencilDrops344

@[expose] public section

/-! Every direction through a drop provides a square restriction.
The size is four on a pure direction and three otherwise. -/
namespace Rect33.Five
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

variable {I : Type*}
    {B : Response K Y} {u : Three K} {b : V K}
    {m : I → Form K} {W : I → Output K} (d : Labels B u b m W)

include d

theorem square_restriction (i : I) :
    ∃ (X : Submodule K (V K)) (H : Submodule K Y),
      finrank K X = finrank K H ∧
      finrank K X = 3 + (if Pure B (m i) then 1 else 0) ∧
      ∀ v, m i v = 0 → ∀ x ∈ X, B v x ∈ H := by
  have size := d.reg.size
  have dV : finrank K (V K) = 4 := by simp [V]
  by_cases hp : Pure B (m i)
  · rw [ite_eq_left hp]
    obtain ⟨f,σ,sn,h⟩ := hp
    obtain ⟨_,eq,nz⟩ := pure_mark d sn h
    have n : f ≠ 0 := by
      intro e
      rw [e,map_zero] at eq
      exact (smul_ne_zero nz (form_nonzero d i)) eq.symm
    have hf := hyperplane_dim f n
    refine ⟨⊤,f.ker,by rw [finrank_top];omega,by rw [finrank_top,dV],?_⟩
    intro v hv x _
    rw [LinearMap.mem_ker,h,hv,zero_mul]
  rw [ite_eq_right hp,add_zero]
  obtain ⟨R,s,h⟩ := d.read i
  have sn : s ≠ 0 := by
    intro z
    apply hp
    apply pure_of_reading (A:=W i) (R:=R) _ (d.live i)
    intro v x
    rw [h v x,z,LinearMap.zero_apply,zero_smul,add_zero]
  have ds := hyperplane_dim s sn
  have into (v : Three K) (hv : m i v = 0) (x) (hx : x ∈ s.ker) : B v x ∈ R.ker := by
    have e := h v x
    rw [hv,zero_smul,LinearMap.mem_ker.mp hx,zero_smul,add_zero] at e
    exact LinearMap.mem_ker.mpr e.symm
  have sub : (m i).ker ≤ R.range := by
    have ex : ∃ x, s x ≠ 0 := by by_contra! g;exact sn (LinearMap.ext g)
    obtain ⟨x,hx⟩ := ex
    intro v hv
    apply (Submodule.smul_mem_iff _ hx).mp
    have e := h v x
    rw [LinearMap.mem_ker.mp hv,zero_smul] at e
    exact ⟨-B v x,by rw [map_neg];exact (neg_eq_of_add_eq_zero_right e.symm)⟩
  have lo := Submodule.finrank_mono sub
  have dp := hyperplane_dim (m i) (form_nonzero d i)
  rw [show finrank K (Three K) = 3 by simp [Three]] at dp
  have dr := R.finrank_range_add_finrank_ker
  obtain ⟨w,hw,inj,_⟩ := full_at d i
  have le : s.ker.map (B w) ≤ R.ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact into w hw x hx
  have hi := Submodule.finrank_mono le
  rw [← (Submodule.equivMapOfInjective _ inj _).finrank_eq] at hi
  exact ⟨s.ker,R.ker,by omega,by omega,into⟩

end
end Rect33.Five

#print axioms Rect33.Five.square_restriction

