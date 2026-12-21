module

public import Diag344
public import Hyper344

@[expose] public section

/-! Three pure lines through one drop would force their output
matrices to share one column line. -/
namespace Rect33.Five
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

variable {I : Type*}
    {B : Response K Y} {u : Three K} {b : V K}
    {m : I → Form K} {W : I → Output K} (d : Labels B u b m W)

include d
omit [FiniteDimensional K Y] in
theorem different (i j : I) (ne : m i ≠ m j) (x : Three K)
    (hx : m j x = 0) (out : x ∉ Submodule.span K {u}) : m i x ≠ 0 := by
  intro hz
  obtain ⟨t,ht⟩ := d.unit
  apply ne
  apply LinearMap.ext
  intro v
  have e := minor_zero (m i) (m j) u x d.un out (d.through i) (d.through j) hz hx v t
  rwa [ht,ht,mul_one,one_mul] at e

omit d [FiniteDimensional K Y] in
theorem hyperplane_dim {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (f : Module.Dual K X) (n : f ≠ 0) :
    finrank K f.ker + 1 = finrank K X := by
  have eq := f.finrank_range_add_finrank_ker
  have low := Submodule.one_le_finrank_iff.mpr (show f.range ≠ ⊥ from fun e => n (LinearMap.range_eq_bot.mp e))
  have high := f.range.finrank_le
  rw [finrank_self] at high
  omega

theorem same_direction {i : I} {f : Module.Dual K Y} {σ : Module.Dual K (V K)}
    (sn : σ ≠ 0) (h : ∀ v x, f (B v x) = m i v * σ x) : along σ (W i) := by
  obtain ⟨t,ht⟩ := d.unit
  obtain ⟨w,hw,inj,_⟩ := full_at d i
  obtain ⟨R,s,read⟩ := d.read i
  have zero := pure_zero d read ⟨f,σ,sn,h⟩
  have nz : f ≠ 0 := by
    intro e
    apply sn
    apply LinearMap.ext
    intro x
    have he := h t x
    rw [e,ht,one_mul] at he
    exact he.symm
  have im : (B w).range = f.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      rw [LinearMap.mem_ker,h,hw,zero_mul]
    rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]]
    have sz := d.reg.size
    have e := hyperplane_dim f nz
    omega
  intro x hx
  have mem : B t x ∈ f.ker := by
    rw [LinearMap.mem_ker,h,LinearMap.mem_ker.mp hx,mul_zero]
  obtain ⟨y,hy⟩ := im.ge mem
  have q := read t x
  have r := read w y
  rw [zero,LinearMap.zero_apply,zero_smul,add_zero,ht,one_smul] at q
  rw [zero,LinearMap.zero_apply,zero_smul,add_zero,hw,zero_smul,hy] at r
  exact LinearMap.mem_ker.mpr (q.trans r.symm)

theorem cross_direction {i : I} {f : Module.Dual K Y} {σ : Module.Dual K (V K)}
    (sn : σ ≠ 0) (h : ∀ v x, f (B v x) = m i v * σ x)
    (j k : I) (pj : Pure B (m j)) (pk : Pure B (m k)) (ik : m i ≠ m k) (jk : m j ≠ m k) :
    along σ (W j) := by
  obtain ⟨w,hw,_,out⟩ := full_at d k
  have iw := different d i k ik w hw out
  have jw := different d j k jk w hw out
  obtain ⟨g,τ,tn,hg⟩ := pj
  obtain ⟨r,ρ,rn,hr⟩ := pk
  obtain ⟨fm,_,sb⟩ := pure_mark d sn h
  obtain ⟨gm,_,_⟩ := pure_mark d tn hg
  obtain ⟨rm,re,rb⟩ := pure_mark d rn hr
  have rn' : r ≠ 0 := by
    intro e
    rw [e,map_zero] at re
    exact (smul_ne_zero rb (form_nonzero d k)) re.symm
  have non : f ∉ Submodule.span K {r} := by
    intro e
    obtain ⟨c,ec⟩ := Submodule.mem_span_singleton.mp e
    have z := h w b
    rw [← ec,LinearMap.smul_apply,hr,hw,zero_mul,smul_zero] at z
    exact mul_ne_zero iw sb z.symm
  let M : Submodule K (Module.Dual K Y) := Submodule.span K {r} ⊔ Submodule.span K {f}
  have eq : M = fiber B u := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr rm)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr fm))
    have lt : Submodule.span K {r} < M := lt_of_le_of_ne le_sup_left (fun he =>
      non (he.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
    have lo := Submodule.finrank_lt_finrank_of_lt lt
    rw [finrank_span_singleton rn'] at lo
    rw [fiber_size d.reg d.un d.bn d.hit]
    exact lo
  have inc : σ.ker ≤ τ.ker := by
    intro x hx
    let E : Module.Dual K Y →ₗ[K] K := Module.Dual.eval K Y (B w x)
    have le : M ≤ E.ker := by
      apply sup_le
      · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        change r (B w x) = 0
        rw [hr,hw,zero_mul]
      apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      change f (B w x) = 0
      rw [h,LinearMap.mem_ker.mp hx,mul_zero]
    have z : g (B w x) = 0 := le (eq.ge gm)
    rw [hg] at z
    exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp z).resolve_left jw)
  exact inc.trans (same_direction d tn hg)

end
end Rect33.Five

#print axioms Rect33.Five.cross_direction

