module

public import Label344

@[expose] public section

/-! At labels in a given direction all diagonal coefficients are
proportional. If the direction is pure they vanish. -/
namespace Rect33.Five
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

variable {I : Type*}
    {B : Response K Y} {u : Three K} {b : V K}
    {m : I → Form K} {W : I → Output K} (d : Labels B u b m W)

include d
theorem diag_value {i : I} {R : Y →ₗ[K] Three K} {s : Module.Dual K (V K)}
    (read : Reading B (m i) (W i) R s) (f : Module.Dual K Y) (hf : f ∈ fiber B u)
    (he : mark B b f = m i) (w : Three K) (hw : m i w = 0)
    (k : Form K) (ku : k u = 0) (kn : k w ≠ 0) :
    s = (-k (W i b) / k w) • f.comp (B w) := by
  obtain ⟨mem,eq⟩ := digit d read k ku
  have eg : k.comp R = k (W i b) • f :=
    mark_inj d.reg d.un d.bn d.hit mem
      ((fiber B u).smul_mem _ hf) (by rw [map_smul,he,eq])
  apply LinearMap.ext
  intro x
  have r := congrArg k (read w x)
  rw [hw,zero_smul,map_zero,map_add,map_smul,smul_eq_mul] at r
  have e : k (R (B w x)) = k (W i b) * f (B w x) := DFunLike.congr_fun eg _
  rw [e] at r
  change s x = (-k (W i b) / k w) * f (B w x)
  rw [div_mul_eq_mul_div,eq_div_iff kn]
  linear_combination -r

theorem pure_mark {i : I} {f : Module.Dual K Y} {σ : Module.Dual K (V K)}
    (sn : σ ≠ 0) (h : ∀ v x, f (B v x) = m i v * σ x) :
    f ∈ fiber B u ∧ mark B b f = σ b • m i ∧ σ b ≠ 0 := by
  have mem : f ∈ fiber B u :=
    fiber_iff.mpr (fun y => by rw [h,d.through,zero_mul])
  have eq : mark B b f = σ b • m i := LinearMap.ext (fun x => (h x b).trans (mul_comm _ _))
  refine ⟨mem,eq,?_⟩
  intro e
  have z : f = 0 :=
    mark_inj d.reg d.un d.bn d.hit mem ((fiber B u).zero_mem)
      (by rw [eq,e,zero_smul,map_zero])
  obtain ⟨t,ht⟩ := d.unit
  apply sn
  apply LinearMap.ext
  intro x
  have r := h t x
  rw [ht,one_mul,z] at r
  exact r.symm

theorem pure_zero {i : I} {R : Y →ₗ[K] Three K} {s : Module.Dual K (V K)}
    (read : Reading B (m i) (W i) R s) (pure : Pure B (m i)) : s = 0 := by
  obtain ⟨f,σ,sn,h⟩ := pure
  obtain ⟨mem,eq,nz⟩ := pure_mark d sn h
  obtain ⟨w,hw,_,out⟩ := full_at d i
  obtain ⟨k,kn,hk⟩ := Submodule.exists_le_ker_of_notMem out
  have e : mark B b ((σ b)⁻¹ • f) = m i := by rw [map_smul,eq,inv_smul_smul₀ nz]
  rw [diag_value d read _ ((fiber B u).smul_mem _ mem) e w hw k
    (hk (Submodule.mem_span_singleton_self _)) kn]
  apply LinearMap.ext
  intro x
  simp [h,hw]

omit d [FiniteDimensional K Y] in
theorem pure_difference {p : Form K} {A D : Output K} {R T : Y →ₗ[K] Three K}
    {s t : Module.Dual K (V K)} (a : Reading B p A R s) (h : Reading B p D T t)
    (c : K) (eq : s = c • t) (ne : A ≠ c • D) : Pure B p := by
  apply pure_of_reading (A:=A - c • D) (R:=R - c • T) _ (sub_ne_zero.mpr ne)
  intro v x
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_sub,smul_comm (p v) c,
    a,h,smul_add,eq,LinearMap.smul_apply,smul_assoc,LinearMap.sub_apply,LinearMap.smul_apply]
  exact add_sub_add_right_eq_sub _ _ _

theorem nonpure_unique (i j : I) (he : m i = m j) (non : ¬ Pure B (m i)) : i = j := by
  obtain ⟨R,s,a⟩ := d.read i
  obtain ⟨T,t,h⟩ := d.read j
  obtain ⟨f,mem,ef⟩ := d.reg.separates _ _ d.un d.bn d.hit
    (mem_hyper.mpr (d.through i))
  obtain ⟨w,hw,_,out⟩ := full_at d i
  obtain ⟨k,kn,hk⟩ := Submodule.exists_le_ker_of_notMem out
  have ku : k u = 0 := hk (Submodule.mem_span_singleton_self _)
  have ei := diag_value d a f mem ef w hw k ku kn
  have ej := diag_value d h f mem (ef.trans he) w (by rw [← he];exact hw) k ku kn
  have nz : -k (W j b) / k w ≠ 0 := by
    intro z
    rw [z,zero_smul] at ej
    apply non
    rw [he]
    apply pure_of_reading (A:=W j) (R:=T) _ (d.live j)
    intro v x
    rw [h v x,ej,LinearMap.zero_apply,zero_smul,add_zero]
  let c := (-k (W i b) / k w) / (-k (W j b) / k w)
  have eq : s = c • t := by rw [ei,ej,smul_smul,show c * _ = _ from div_mul_cancel₀ _ nz]
  rw [← he] at h
  exact d.unique i j he c (by_contra (fun bad => non (pure_difference a h c eq bad)))

end
end Rect33.Five

#print axioms Rect33.Five.pure_zero
#print axioms Rect33.Five.nonpure_unique

