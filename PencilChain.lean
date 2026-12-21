module

public import PencilInvariant
public import CyclicThree

@[expose] public section

/-! A change of basis yielding the overlapping left and right
three-coordinate projections in dimension four. -/
namespace Square39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K : Type*} [Field K]

structure Chain (d e : RowMap K) where
  p : P3 K
  q : P3 K
  r : P3 K
  w : V K
  x : V K
  y : V K
  z : V K
  span : ∀ v : P3 K, ∃ a b c : K, v = a • p + b • q + c • r
  ker : d.ker = Submodule.span K {w}
  dx : d x = p
  dy : d y = q
  dz : d z = r
  ew : e w = p
  ex : e x = q
  ey : e y = r
  ez : e z = 0

theorem make_chain [IsAlgClosed K] (d e : RowMap K) (reg : rowRegular d e) :
    Nonempty (Chain d e) := by
  obtain ⟨k,_,hk,L,hL⟩ := chain_head _ _ reg
  have dk : d k = 0 := by
    apply LinearMap.mem_ker.mp
    rw [hk]
    exact Submodule.subset_span (by simp)
  let p := e k
  let A := e.comp L
  have span := cyclic_span A p (by
    intro F hp fixed
    apply invariant_top d e reg A F fixed
    intro x
    have h : x - L (d x) ∈ d.ker := by rw [LinearMap.mem_ker,map_sub,hL,sub_self]
    rw [hk] at h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    change e x - e (L (d x)) ∈ F
    rw [← map_sub,← hc,map_smul]
    exact F.smul_mem _ hp)
  let q := A p
  let r := A q
  obtain ⟨c,b,a,h⟩ := span (-A r)
  refine ⟨⟨p,q+a • p,r+a • q+b • p,k,L p + a • k,
    L q+a • L p+b • k,L r+a • L q+b • L p+c • k,?_,hk,?_,?_,?_,rfl,?_,?_,?_⟩⟩
  · intro v
    obtain ⟨i,j,l,hv⟩ := span v
    refine ⟨i - a*(j-a*l)-b*l,j-a*l,l,?_⟩
    change v = i • p + j • q + l • r at hv
    rw [hv]
    module
  · simp only [map_add,map_smul,hL,dk,smul_zero,add_zero]
  · simp only [map_add,map_smul,hL,dk,smul_zero,add_zero]
  · simp only [map_add,map_smul,hL,dk,smul_zero,add_zero]
  · simp only [map_add,map_smul];rfl
  · simp only [map_add,map_smul];rfl
  · simp only [map_add,map_smul]
    change -e (L r) = c • e k + b • e (L p) + a • e (L q) at h
    rw [show e (L r) = -(c • e k + b • e (L p) + a • e (L q)) from neg_eq_iff_eq_neg.mp h]
    abel

end
end Square39
