module

public import AxisMix334
public import Proportion334

@[expose] public section

/-! Choose a reference pair with both ranks two. Each full-rank
pencil value has the same kernel and range. At most one projective
full-rank value acts by scalar multiplication on the range. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

structure Anchor (a : Alg K I) (L : PencilSpace K) where
  i : I
  v : P K
  t : P K
  b : Both a i
  r : Axis a L i v
  ht : t ⬝ᵥ v = 1

variable {a : Alg K I} {L : PencilSpace K}

theorem anchor_exists [IsAlgClosed K] (hr : Fintype.card I = 26) (h : Dense (Chosen a L 3)) :
    Nonempty (Anchor a L) := by
  obtain ⟨i,hu,hv⟩ := balanced a L hr h
  obtain ⟨v,r⟩ := has_axis a L i h ⟨hu,hv⟩
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ r.nonzero
  exact ⟨i,v,t,⟨hu,hv⟩,r,ht⟩

namespace Anchor
variable (p : Anchor a L)

def A := mix a p.i p.t
def X := (a.V p.i).mulVecLin.range
theorem dim : finrank K p.X = 2 := p.b.right

theorem into (D : Col K) : (p.A D).range ≤ p.X := mix_range a p.i p.t D

theorem nonzero (D : Col K) (hd : D ∈ L.space) (dn : D ≠ 0) : p.A D ≠ 0 :=
  axis_nonzero a L p.i p.v p.r p.t p.ht p.b D hd dn

theorem full (D : Col K) (hd : D ∈ L.space)
    (eq : (rowMap D (a.V p.i)).range = p.X) : (p.A D).range = p.X :=
  (axis_range a L p.i p.v p.r p.t p.ht D hd).trans eq

theorem kernel (D : Col K) (hd : (p.A D).range = p.X) :
    (p.A D).ker = (a.U p.i).mulVecLin.ker := by
  symm
  have sub : (a.U p.i).mulVecLin.ker ≤ (p.A D).ker := by
    intro y hy
    change rowMap D (a.V p.i) (p.t ⨯₃ (a.U p.i).mulVecLin y) = 0
    rw [LinearMap.mem_ker.mp hy,map_zero,map_zero]
  apply Submodule.eq_of_le_of_finrank_le sub
  have d := (p.A D).finrank_range_add_finrank_ker
  rw [hd,p.dim] at d
  have u := (a.U p.i).mulVecLin.finrank_range_add_finrank_ker
  rw [show finrank K (a.U p.i).mulVecLin.range = 2 from p.b.left] at u
  exact Nat.le_of_add_le_add_left (d.trans u.symm).le

set_option maxHeartbeats 800000 in
theorem scalar (D : Col K) (hd : (p.A D).range = p.X)
    (bad : ¬ ∃ y ∈ p.X, y ⨯₃ p.A D y ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ y ∈ p.X, p.A D y = c • y := by
  push Not at bad
  have d : 2 ≤ finrank K p.X.subtype.range := by rw [Submodule.range_subtype,p.dim]
  obtain ⟨c,hc⟩ := wedge_proportional p.X.subtype ((p.A D).domRestrict p.X)
    d (fun y => bad y.val y.property)
  have eq (y : P K) (hy : y ∈ p.X) : p.A D y = c • y :=
    DFunLike.congr_fun hc (⟨y,hy⟩ : p.X)
  refine ⟨c,?_,eq⟩
  intro z
  have sub : p.X ≤ (p.A D).ker := by
    intro y hy
    rw [LinearMap.mem_ker,eq y hy,z,zero_smul]
  have low := Submodule.finrank_mono sub
  have r := (p.A D).finrank_range_add_finrank_ker
  rw [hd,p.dim,show finrank K (P K) = 3 by simp [P]] at r
  rw [p.dim] at low
  have bad := (Nat.add_le_add_left low 2).trans r.le
  exact (by decide : ¬ 4 ≤ 3) bad

theorem not_both_scalar (D E : Col K) (d : D ∈ L.space) (e : E ∈ L.space)
    (ind : E ∉ Submodule.span K {D})
    (hd : (p.A D).range = p.X) (he : (p.A E).range = p.X)
    (bd : ¬ ∃ y ∈ p.X, y ⨯₃ p.A D y ≠ 0)
    (be : ¬ ∃ y ∈ p.X, y ⨯₃ p.A E y ≠ 0) : False := by
  obtain ⟨c,cn,hc⟩ := p.scalar D hd bd
  obtain ⟨b,_,hb⟩ := p.scalar E he be
  let F := c • E - b • D
  have fn : F ≠ 0 := fun h => ind ((Submodule.smul_mem_iff _ cn).mp
    (Submodule.mem_span_singleton.mpr ⟨b,(sub_eq_zero.mp h).symm⟩))
  apply p.nonzero F (L.space.sub_mem (L.space.smul_mem _ e) (L.space.smul_mem _ d)) fn
  apply LinearMap.ext
  intro y
  have im := hd.le (show p.A D y ∈ (p.A D).range from ⟨y,rfl⟩)
  have k : c • y - p.A D y ∈ (p.A D).ker := by
    rw [LinearMap.mem_ker,map_sub,map_smul,hc _ im,sub_self]
  rw [p.kernel _ hd,← p.kernel _ he,LinearMap.mem_ker,map_sub,map_smul,hb _ im] at k
  unfold F
  rw [map_sub,map_smul,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  exact k

end Anchor
end
end Rank334

#print axioms Rank334.Anchor.not_both_scalar
