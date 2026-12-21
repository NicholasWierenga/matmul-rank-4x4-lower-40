module

public import TriTest344
public import GoodSix344

@[expose] public section

/-! Evaluation at some direction identifies the four physical
tests with the whole row space. They fill the joint symmetrizer. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {η : V K}

structure Frame (a : Rect K I) (η : V K) : Prop extends Window a η where
  hz : finrank K (Z a η) = 6
  hd : finrank K (D a η) = 2
  he : finrank K (E a η) = 4

variable [IsAlgClosed K] (r : Frame a η)
include r

local instance : AddCommGroup (Rank344.H a η) :=
  Submodule.addCommGroup (R:=K) (M:=Three K →ₗ[K] V K) _

theorem rows : Five39.RowData (X:=Rank344.H a η) (B a η) (evalH a η) :=
  ⟨by simp,by simp,fun x => H_sym _ _ r.n.nonzero x.property,
    fun _ _ h => Subtype.ext h,no_line r.n r.hz r.he,good r.n r.hz r.he,at_two r.n r.low⟩

theorem complete : Rank344.H a η = jointSymmetrizer (B a η) := by
  let G := jointSymmetrizer (B a η)
  let _ : AddCommGroup G := Submodule.addCommGroup (R:=K) (M:=Three K →ₗ[K] V K) _
  let T : Three K →ₗ[K] G →ₗ[K] V K := G.subtype.flip
  have m : Five39.RowData (B a η) T :=
    ⟨by simp,by simp,fun x => x.property,fun _ _ h => Subtype.ext h,
      no_line r.n r.hz r.he,good r.n r.hz r.he,at_two r.n r.low⟩
  apply Submodule.eq_of_le_of_finrank_le (H_sym _ _ r.n.nonzero)
  rw [Rank344.dim_H,r.he]
  exact Five39.RowData.dimension _ _ m

theorem eval_bound (u : Three K) (un : u ≠ 0) : finrank K (evalH a η u).ker ≤ 2 := by
  have le := eval_two r.toWindow r.hd.ge (no_line r.n r.hz r.he) u un
  have d := LinearMap.finrank_range_add_finrank_ker (V:=Rank344.H a η) (V₂:=V K) (evalH a η u)
  rw [Rank344.dim_H,r.he] at d
  omega

theorem iso : ∃ u, goodAt (B a η) u ∧ Function.Bijective (evalH a η u) := by
  obtain ⟨u,hu,inj⟩ := Five39.RowData.some_injective (rows r) (eval_bound r)
  have eq : finrank K (Rank344.H a η) = finrank K (V K) := by
    rw [Rank344.dim_H,r.he]
    simp [V]
  exact ⟨u,hu,inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj⟩

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

omit [IsAlgClosed K] in
theorem onto_of_eval (u : Three K) (hu : Function.Surjective (evalH a η u)) :
    Function.Surjective (normalizedRead a η u) := by
  have sub : planeValues a η ≤ (normalizedRead a η u).range.map (planeValues a η).subtype := by
    apply iSup_le
    intro v
    rintro _ ⟨x,rfl⟩
    obtain ⟨C,rfl⟩ := hu x
    refine ⟨_,⟨C.val v,rfl⟩,?_⟩
    apply LinearMap.ext
    intro z
    change response a η u (C.val v) z = response a η v (C.val u) z
    rw [response_val,response_val]
    exact congrArg Subtype.val (H_sym _ _ r.n.nonzero C.property z u v)
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  have le := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at le
  exact le

theorem width : 3 ≤ finrank K (planeValues a η) ∧ finrank K (planeValues a η) ≤ 4 := by
  obtain ⟨u,hu,bij⟩ := iso r
  have sur := onto_of_eval r u bij.2
  have e := (normalizedRead a η u).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,
    show finrank K (V K) = 4 by simp [V]] at e
  have small : finrank K (normalizedRead a η u).ker ≤ 1 := by
    rw [normalized_kernel,response_kernel]
    exact hu.2
  omega

end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.iso
#print axioms Rect33.Low.Six.width
#print axioms Rect33.Low.Six.complete
