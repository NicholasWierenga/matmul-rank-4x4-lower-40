module

public import CubicTriple40

@[expose] public section

/-! A common root gives a direction whose contracted
alternating relations have dimension at most two. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}


def line (a : Square K I) (η x : V K) : coordinateHyperplane η →ₗ[K] I → K :=
  a.toCoefficients.beta.comp ((vecMulVecBilin K K x).domRestrict (coordinateHyperplane η))

theorem line_mem (x : V K) : (line a η x).range ≤ B0 a η := by
  rintro _ ⟨h,rfl⟩
  refine ⟨vecMulVec x h.val,(mem_matricesInto _ _).mpr ?_,rfl⟩
  rintro _ ⟨y,rfl⟩
  rw [vecMulLinear_apply,vecMul_vecMulVec]
  exact Submodule.smul_mem _ _ h.property

theorem line_dim (prep : Prepared a η) {x : V K} (xn : x ≠ 0) :
    finrank K (line a η x).range = 3 := by
  have inj : Function.Injective (line a η x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro h e
    have zero : vecMulVec x h.val = 0 := a.beta_injective (e.trans (map_zero _).symm)
    exact Subtype.ext (((outerProduct_eq_zero_iff _ _).mp zero).resolve_left xn)
  rw [LinearMap.finrank_range_of_inj inj]
  exact Nat.add_right_cancel (hyper_dim _ prep.hη)

theorem supply (prep : Prepared a η) {x u : V K} (xn : x ≠ 0) (un : u ≠ 0)
    {D : Submodule K (I → K)} (all : ∀ h : coordinateHyperplane η,
      words a η u * col a x h.val ∈ D) : 3 ≤ finrank K D := by
  have le : (line a η x).range.map (FiveFour.times a η u) ≤ D := by
    rintro _ ⟨_,⟨h,rfl⟩,rfl⟩
    exact all h
  have d := Submodule.finrank_mono le
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
    (times_injective prep (line_mem x) un),line_dim prep xn] at d
  exact d

theorem kills [IsAlgClosed K] {g q : K[X]} (A : Model5 a η S g q)
    (fn : f ≠ 0) {x : V K} (xn : x ≠ 0)
    (hide : ∀ u, f ⬝ᵥ u = 0 → ∀ C ∈ Rank344.Phys a η, x ⬝ᵥ (u ᵥ* C) = 0) :
    finrank K ((active a η).map (pick f)) ≤ 2 := by
  let H := coordinateHyperplane f
  let D := active a η ⊓ (pick f).ker
  have inc (u) (hu : u ∈ H) (v) (hv : v ∈ H) (w) (hw : w ∈ (line a η x).range) :
      edge a η u v w ∈ D := by
    obtain ⟨h,rfl⟩ := hw
    refine ⟨Pin.pure (hide _ hu) (hide _ hv) h,?_⟩
    change edge a η u v (line a η x h) f = 0
    rw [edge_val,dotProduct_comm u f,dotProduct_comm v f,show f ⬝ᵥ u = 0 from hu,
      show f ⬝ᵥ v = 0 from hv,zero_smul,zero_smul,sub_zero]
  have low : 8 ≤ finrank K D := eight A.base.win.prep (line_mem x)
    (line_dim A.base.win.prep xn) (Nat.add_right_cancel (hyper_dim _ fn)) inc
  have hi := (count_kernel (pick f) (active a η)).le.trans (cap_active A)
  change finrank K ((active a η).map (pick f)) + finrank K D ≤ 10 at hi
  omega

theorem all_pulses {u v y : V K} (un : f ⬝ᵥ u ≠ 0)
    (out : v ∉ Submodule.span K {u}) (yn : y ≠ 0) (prep : Prepared a η)
    (hit : ∀ h : coordinateHyperplane η, pulse a η u v y h.val ∈ active a η) :
    3 ≤ finrank K ((active a η).map (pick f)) := by
  let w := (f ⬝ᵥ u) • v - (f ⬝ᵥ v) • u
  have wn : w ≠ 0 := by
    intro e
    exact out ((Submodule.smul_mem_iff _ un).mp
      (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp e).symm⟩))
  apply supply prep yn wn
  intro h
  refine ⟨_,hit h,?_⟩
  change edge a η u v (col a y h.val) f = words a η w * _
  unfold w
  rw [edge_val,dotProduct_comm u f,dotProduct_comm v f,map_sub,map_smul,map_smul,sub_mul,
    smul_mul_assoc,smul_mul_assoc]


end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.kills
