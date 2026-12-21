module

public import Safe344
public import Off344

@[expose] public section

/-! When all supported rows lie in a common line, the second
conductor embeds into the kernel of the deleted reading on the hyperplane. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Rect K I) (η : V K)
open scoped Classical

theorem realize_mem (z : Z a η) (u : Three K) :
    realize a η z u ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
  have mem : rectWord a η u * z.val ∈ rectB a η :=
    mem_conductor.mp z.property _ ⟨_,(hyperplaneInput η u).property,rfl⟩
  obtain ⟨B,hB,hb⟩ := mem
  rwa [← a.beta_injective (hb.trans (beta_realize _ _ z u).symm)]

variable (u : Three K) (G : Set I) (miss : ∀ i ∈ G, rectWord a η u i = 0)
    (one : finrank K (a.toCoefficients.supportedTestImage G) = 1)
include miss one

theorem column_in_kernel :
    ((LinearMap.mulLeft K (rectWord a η u)).domRestrict (Z a η)).range ≤
      ((deletedBeta a G).domRestrict (rowHyper η)).ker.map
        ((a.toCoefficients.beta.comp (mulLeftLinearMap (Fin 4) K
          (includeRow (a.toCoefficients.supportedTestImage G)))).domRestrict (rowHyper η)) := by
  rintro _ ⟨z,rfl⟩
  let R := a.toCoefficients.supportedTestImage G
  let B := realize a η z u
  have sub : R ≤ B.vecMulLinear.ker := by
    intro x hx
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp (off_rows a η u G miss hx)) z
  have eq := chart_lift R one B sub
  have mem : projectRow R * B ∈ rowHyper η := by
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨x,rfl⟩
    rw [vecMulLinear_apply,← vecMul_vecMul]
    exact (mem_matricesInto _ _).mp (realize_mem a η z u) ⟨_,rfl⟩
  have val : a.toCoefficients.beta (includeRow R * (projectRow R * B)) =
      rectWord a η u * z.val := by rw [eq];exact beta_realize a η z u
  refine ⟨⟨_,mem⟩,?_,val⟩
  apply LinearMap.mem_ker.mpr
  funext i
  change a.toCoefficients.beta (includeRow R * (projectRow R * B)) i.val = 0
  rw [val,Pi.mul_apply,miss i.val i.property,zero_mul]

theorem projected_cap (n : Normal a η) (un : u ≠ 0)
    (z : 8 ≤ finrank K (Z a η)) :
    finrank K ((deletedBeta a G).domRestrict (rowHyper η)).range ≤ 1 := by
  let F := (LinearMap.mulLeft K (rectWord a η u)).domRestrict (Z a η)
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w ew
    have mn : rectWord a η u ≠ 0 := fun e =>
      un (rectWord_inj a η n.nonzero (e.trans (map_zero _).symm))
    have mem := conductor_le_of_one_mem (rectB a η) _ n.one w.property
    exact Subtype.ext ((n.nz _ ⟨_,(hyperplaneInput η u).property,rfl⟩ _ mem ew).resolve_left mn)
  have hi := (Submodule.finrank_mono (column_in_kernel a η u G miss one)).trans
    (Submodule.finrank_map_le _ _)
  change finrank K F.range ≤ _ at hi
  rw [LinearMap.finrank_range_of_inj inj] at hi
  have d := ((deletedBeta a G).domRestrict (rowHyper η)).finrank_range_add_finrank_ker
  have hf : finrank K (coordinateHyperplane η) = 3 := by have := hyper_dim η n.nonzero;omega
  have d9 : finrank K (rowHyper η) = 9 := by
    rw [rowHyper,finrank_matricesInto,Fintype.card_fin,hf]
  rw [d9] at d
  refine Nat.le_of_add_le_add_right (show _ + 8 ≤ 1 + 8 from ?_)
  exact (Nat.add_le_add_left (z.trans hi) _).trans d.le

end
end Rect33

#print axioms Rect33.projected_cap

