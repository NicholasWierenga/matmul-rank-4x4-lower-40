module

public import PlaneCode344

@[expose] public section

/-! Shortening a minimal product by one coordinate preserves all
positions distinguished by the other factor. We also allow a formal
extra position, given by a rank-one functional on the product. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]


abbrev Code (K I : Type*) [Field K] := Submodule K (I → K)
abbrev Reader (K I : Type*) [Field K] := Module.Dual K (I → K)

structure Critical (X Y : Code K I) : Prop where
  nz : ∀ x ∈ X, ∀ y ∈ Y, x*y = 0 → x = 0 ∨ y = 0
  dim : finrank K (X*Y) + 1 = finrank K X + finrank K Y

structure Position (X Y : Code K I) (p s l : Reader K I) : Prop where
  left : ∃ x ∈ X, p x ≠ 0
  right : ∃ y ∈ Y, s y ≠ 0
  eval : ∀ x ∈ X, ∀ y ∈ Y, l (x*y) = p x * s y

def cut (Y : Code K I) (i : I) : Code K I := Y ⊓ (LinearMap.proj i).ker

variable {X Y : Code K I} {p s l : Reader K I} {i : I}

omit [Fintype I] in
theorem coord_position (lx : active X i) (ly : active Y i) :
    Position X Y (LinearMap.proj i) (LinearMap.proj i) (LinearMap.proj i) :=
  ⟨lx,ly,fun _ _ _ _ => rfl⟩

theorem cut_dim (live : active Y i) : finrank K (cut Y i) + 1 = finrank K Y := by
  let f := coordinateEval Y i
  have eq : f.ker.map Y.subtype = cut Y i := by
    apply le_antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    intro y hy
    exact ⟨⟨y,hy.1⟩,hy.2,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero ((coordinateEval_ne_zero_iff Y i).mpr live)

variable (c : Critical X Y) (lx : active X i) (ly : active Y i) (two : 2 ≤ finrank K Y)
include c lx ly two

theorem cut_pair : Critical X (cut Y i) ∧ X * cut Y i = cut (X*Y) i := by
  have nz : ∀ x ∈ X, ∀ y ∈ cut Y i, x*y = 0 → x = 0 ∨ y = 0 :=
    fun x hx y hy => c.nz x hx y hy.1
  obtain ⟨x,hx,xn⟩ := lx
  obtain ⟨y,hy,yn⟩ := ly
  have nX := X.ne_bot_iff.mpr ⟨x,hx,fun e => xn (congrFun e i)⟩
  have ty := cut_dim (show active Y i from ⟨y,hy,yn⟩)
  have te := cut_dim (show active (X*Y) i from
    ⟨x*y,Submodule.mul_mem_mul hx hy,mul_ne_zero xn yn⟩)
  have ny := Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K (cut Y i) by omega)
  have growth := coordinate_product_growth_of_noZeroDivisors _ _ nX ny nz
  have sub : X * cut Y i ≤ cut (X*Y) i := by
    apply Submodule.mul_le.mpr
    intro v hv w hw
    refine ⟨Submodule.mul_mem_mul hv hw.1,?_⟩
    change v i * w i = 0
    rw [show w i = 0 from hw.2,mul_zero]
  have dim := c.dim
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  refine ⟨⟨nz,?_⟩,eq⟩
  rw [eq]
  omega

theorem keep_position (q : Position X Y p s l)
    (diff : ∃ x ∈ X, x i = 0 ∧ p x ≠ 0) : Position X (cut Y i) p s l := by
  refine ⟨q.left,?_,fun x hx y hy => q.eval x hx y hy.1⟩
  by_contra! gone
  have zero : X * cut Y i ≤ l.ker := by
    apply Submodule.mul_le.mpr
    intro x hx y hy
    rw [LinearMap.mem_ker,q.eval x hx y hy.1,gone _ hy,mul_zero]
  rw [(cut_pair c lx ly two).2] at zero
  obtain ⟨x,hx,off,non⟩ := diff
  obtain ⟨y,hy,yn⟩ := q.right
  have mem : x*y ∈ cut (X*Y) i := by
    refine ⟨Submodule.mul_mem_mul hx hy,?_⟩
    change x i * y i = 0
    rw [off,zero_mul]
  exact (mul_ne_zero non yn) ((q.eval x hx y hy).symm.trans (LinearMap.mem_ker.mp (zero mem)))

theorem keep_active (j : I) (lj : active X j) (rj : active Y j)
    (diff : ∃ x ∈ X, x i = 0 ∧ x j ≠ 0) : active (cut Y i) j :=
  (keep_position c lx ly two (coord_position lj rj) diff).right

end
end Rect33.Two

#print axioms Rect33.Two.keep_position

