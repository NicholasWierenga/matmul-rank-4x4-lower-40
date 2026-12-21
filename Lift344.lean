module

public import CriticalSize344

@[expose] public section

/-! Symmetry gives a new rank-one functional on the product whose
first factor annihilates every first word from the original column. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {η θ : V K} (q : Window a η θ)
include q

theorem Window.position :
    ∃ p s l : Reader K I, Position (plane a η θ) (quiet a η θ) p s l ∧
      ∀ u, p (rectWord a η u) = 0 := by
  obtain ⟨y,hy,v,nt⟩ := q.nonzero_family
  let m := rectWord a θ v
  let T := family a θ y v
  have incl (w : Three K) : rectWord a θ w ∈ plane a η θ := Submodule.mem_sup_right ⟨w,rfl⟩
  have line (x) (hx : x ∈ plane a η θ) (z) (hz : z ∈ quiet a η θ) :
      ∃ c : K, c • T = dualTest a θ (x*z) :=
    Submodule.mem_span_singleton.mp
      (q.lies_on y hy v nt (Submodule.mem_map_of_mem (Submodule.mul_mem_mul hx hz)))
  have vn : T v ≠ 0 := by
    intro zero
    apply nt
    apply LinearMap.ext
    intro w
    obtain ⟨c,hc⟩ := line _ (incl w) y hy
    rw [family_sym a θ y v w,family_val,← hc,LinearMap.smul_apply,zero,smul_zero]
    rfl
  obtain ⟨b,bn⟩ := DFunLike.ne_iff.mp vn
  obtain ⟨i,entry⟩ := Function.ne_iff.mp bn
  let d := T v b i
  have dn : d ≠ 0 := entry
  let l : Reader K I :=
    d⁻¹ • (LinearMap.proj i).comp ((LinearMap.applyₗ b).comp
      ((LinearMap.applyₗ v).comp (dualTest a θ)))
  have val (w : I → K) : l w = d⁻¹ * dualTest a θ w v b i := rfl
  have unit : l (m*y) = 1 := by
    rw [val]
    exact inv_mul_cancel₀ dn
  have read (x) (hx : x ∈ plane a η θ) (z) (hz : z ∈ quiet a η θ) :
      dualTest a θ (x*z) = l (x*z) • T := by
    obtain ⟨c,hc⟩ := line x hx z hz
    have e : l (x*z) = c := by
      rw [val,← hc,LinearMap.smul_apply,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
        mul_left_comm,show T v b i = d from rfl,inv_mul_cancel₀ dn,mul_one]
    rw [e,hc]
  have off (x) (hx : x ∈ first a η) (z) (hz : z ∈ quiet a η θ) :
      l (x*z) = 0 := by
    have eq := LinearMap.mem_ker.mp (silent_le a θ ((mem_conductor.mp hz _ hx).2))
    rw [val,eq]
    simp
  let p := l.comp (LinearMap.mulRight K y)
  let s := l.comp (LinearMap.mulLeft K m)
  refine ⟨p,s,l,⟨⟨m,incl v,by change l (m*y) ≠ 0;rw [unit];exact one_ne_zero⟩,
    ⟨y,hy,by change l (m*y) ≠ 0;rw [unit];exact one_ne_zero⟩,?_⟩,
    fun u => off _ ⟨u,rfl⟩ y hy⟩
  intro x hx z hz
  obtain ⟨r,hr,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  change l ((r + rectWord a θ w) * z) =
    l ((r + rectWord a θ w) * y) * l (m*z)
  rw [add_mul,add_mul,map_add,map_add,off r hr z hz,off r hr y hy,zero_add,zero_add]
  have e := exchange a θ θ w v z
  rw [read _ (incl w) z hz,read _ (incl v) z hz] at e
  change l (rectWord a θ w * z) • T v = l (rectWord a θ v * z) • T w at e
  have tw : T w = l (rectWord a θ w * y) • T v := by
    unfold T
    rw [family_sym a θ y v w,family_val,read _ (incl w) y hy,LinearMap.smul_apply]
  rw [tw,smul_smul,mul_comm (l (rectWord a θ v * z))] at e
  exact (smul_left_injective K vn) e

end
end Rect33.Two

#print axioms Rect33.Two.Window.position

