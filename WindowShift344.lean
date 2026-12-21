module

public import Lift344
public import Transfer344

@[expose] public section

/-! Changing the first column within a fixed plane preserves the
six-space, the shared second code and the simultaneous kernel. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K) (c : K)

theorem change_word (u : Three K) :
    rectWord a (η + c • θ) u = rectWord a η u + c • rectWord a θ u := by
  funext i
  simp only [rectWord_value,points,mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,
    Pi.add_apply,Pi.smul_apply]

theorem change_dual (x : I → K) : dualTest a (η + c • θ) x =
    dualTest a η x + c • dualTest a θ x := by
  apply LinearMap.ext
  intro u
  change rowLinearEquiv (gammaOut a (rectWord a (η + c • θ) u * x)) =
    rowLinearEquiv (gammaOut a (rectWord a η u * x)) +
      c • rowLinearEquiv (gammaOut a (rectWord a θ u * x))
  rw [change_word,add_mul,smul_mul_assoc,map_add,map_smul,map_add,map_smul]

theorem change_plane : plane a (η + c • θ) θ = plane a η θ := by
  apply le_antisymm
  · apply sup_le _ le_sup_right
    rintro _ ⟨u,rfl⟩
    rw [change_word]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨u,rfl⟩)
      (Submodule.smul_mem _ c (Submodule.mem_sup_right ⟨u,rfl⟩))
  apply sup_le _ le_sup_right
  rintro _ ⟨u,rfl⟩
  have mem : rectWord a (η + c • θ) u ∈ plane a (η + c • θ) θ :=
    Submodule.mem_sup_left ⟨u,rfl⟩
  have e := Submodule.sub_mem _ mem
    (Submodule.smul_mem _ c (Submodule.mem_sup_right (show rectWord a θ u ∈ first a θ from ⟨u,rfl⟩)))
  rwa [change_word,add_sub_cancel_right] at e

theorem change_shared : sharedB a (η + c • θ) θ = sharedB a η θ := by
  apply le_antisymm
  · rintro _ ⟨hx,⟨D,hD,rfl⟩⟩
    have h := (beta_kills a θ D).mp ⟨D,hD,rfl⟩
    have z := (beta_kills a _ _).mp hx
    rw [mulVec_add,mulVec_smul,h,smul_zero,add_zero] at z
    exact ⟨(beta_kills _ _ _).mpr z,⟨D,hD,rfl⟩⟩
  rintro _ ⟨hx,⟨D,hD,rfl⟩⟩
  have h := (beta_kills a θ D).mp ⟨D,hD,rfl⟩
  refine ⟨(beta_kills _ _ _).mpr ?_,⟨D,hD,rfl⟩⟩
  rw [mulVec_add,mulVec_smul,h,smul_zero,add_zero]
  exact (beta_kills _ _ _).mp hx

structure Good (a : Rect K I) (η : V K) : Prop where
  nonzero : η ≠ 0
  live : ∀ i, active (first a η) i
  high : finrank K (silent a η) ≤ 13
  low : ∀ θ, 4 ≤ finrank K (quiet a η θ)

variable {a η θ} (q : Window a η θ)
include q

theorem Window.shift (h : Good a (η + c • θ)) : Window a (η + c • θ) θ := by
  refine ⟨h.nonzero,?_,h.live,?_,?_,h.high,h.low θ⟩
  · have d := plane_size a η θ q.nonzero q.out
    rw [← change_plane a η θ c] at d
    intro mem
    obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp mem
    have sub : first a θ ≤ first a (η + c • θ) := by
      rintro _ ⟨u,rfl⟩
      refine ⟨r • u,?_⟩
      rw [map_smul]
      funext i
      simp only [rectWord_value,points,Pi.smul_apply]
      rw [← dotProduct_smul,← mulVec_smul,e]
    rw [plane,sup_eq_left.mpr sub,first_size a _ h.nonzero] at d
    omega
  · rw [change_plane,change_shared]
    exact q.nz
  rw [change_shared]
  rintro x ⟨hx,hθ⟩
  have eq := LinearMap.mem_ker.mp hx
  rw [change_dual,LinearMap.mem_ker.mp hθ,smul_zero,add_zero] at eq
  exact q.same ⟨LinearMap.mem_ker.mpr eq,hθ⟩

theorem Window.table (sep : distinguishes (plane a η θ) Set.univ)
    (live : ∀ i, active (sharedB a η θ) i) :
    ∃ p s l, Table (plane a η θ) (quiet a η θ) Set.univ p s l ∧
      ∀ u, p (rectWord a η u) = 0 := by
  obtain ⟨p,s,l,pos,hp⟩ := q.position
  have first_live (i : I) : active (plane a η θ) i := by
    obtain ⟨x,hx,ne⟩ := q.live i
    exact ⟨x,Submodule.mem_sup_left hx,ne⟩
  have other (i : I) : active (quiet a η θ) i := by
    obtain ⟨y,hy,yn⟩ := live i
    exact active_before _ _ _ rfl i ⟨y,q.critical.2.2 hy,yn⟩
  refine ⟨p,s,l,⟨q.critical.1,pos,fun i _ => first_live i,fun i _ => other i,sep,?_⟩,hp⟩
  intro i _
  obtain ⟨x,hx,ne⟩ := pos.left
  obtain ⟨_,⟨u,rfl⟩,vn⟩ := q.live i
  let r := x i / rectWord a η u i
  refine ⟨x - r • rectWord a η u,
    Submodule.sub_mem _ hx (Submodule.smul_mem _ r (Submodule.mem_sup_left ⟨u,rfl⟩)),?_,?_⟩
  · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,show r * _ = _ from div_mul_cancel₀ _ vn,sub_self]
  rw [map_sub,map_smul,hp,smul_zero,sub_zero]
  exact ne

end
end Rect33.Two

#print axioms Rect33.Two.Window.shift
#print axioms Rect33.Two.Window.table

