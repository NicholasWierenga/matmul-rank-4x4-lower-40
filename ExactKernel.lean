module

public import ThreeEdges

@[expose] public section

/-! Layouts with all six compatibility equations have a common
factor in the full conductor. -/
namespace High39.Growth
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {M : Submodule K (I → K)}
variable (D : FourLabels M) (B : Submodule K (I → K))

abbrev allEdges := (errors D B).ker

def combine : allEdges D B →ₗ[K] (I → K) :=
  let e (i : Fin 4) := B.subtype.comp ((LinearMap.proj i).comp
    ((partials D B).subtype.comp (allEdges D B).subtype))
  e 0 + e 1 + e 2 + e 3

omit [Fintype I] in
theorem all_six (x : allEdges D B) (i j : Fin 4) :
    D.w i * (x.val.val j).val = D.w j * (x.val.val i).val := by
  have h := LinearMap.mem_ker.mp x.property
  let y := fun i => (x.val.val i).val
  have a : D.w 2 * y 3 = D.w 3 * y 2 := sub_eq_zero.mp (congrArg (fun t => t.1.val) h)
  have b : D.w 3 * y 1 = D.w 1 * y 3 := sub_eq_zero.mp (congrArg (fun t => t.2.1.val) h)
  have c : D.w 1 * y 2 = D.w 2 * y 1 := sub_eq_zero.mp (congrArg (fun t => t.2.2.val) h)
  have e := partial_all D B x.val
  fin_cases i <;> fin_cases j
  · rfl
  · exact e 1
  · exact e 2
  · exact e 3
  · exact (e 1).symm
  · rfl
  · exact c
  · exact b.symm
  · exact (e 2).symm
  · exact c.symm
  · rfl
  · exact a
  · exact (e 3).symm
  · exact b
  · exact a.symm
  · rfl

omit [Fintype I] in
theorem recover (x : allEdges D B) (i : Fin 4) :
    D.w i * combine D B x = (x.val.val i).val := by
  change D.w i * ((x.val.val 0).val + (x.val.val 1).val + (x.val.val 2).val + (x.val.val 3).val) = _
  rw [mul_add,mul_add,mul_add,all_six D B x i 0,all_six D B x i 1,all_six D B x i 2,
    all_six D B x i 3,← add_mul,← add_mul,← add_mul,D.sum,one_mul]

theorem exact_bound : finrank K (allEdges D B) ≤ finrank K (conductor B M) := by
  have sub : (combine D B).range ≤ conductor B M := by
    rintro _ ⟨x,rfl⟩
    apply mem_conductor.mpr
    intro m hm
    obtain ⟨p,q,r,s,rfl⟩ := D.span m hm
    rw [add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
      recover,recover,recover,recover]
    exact B.add_mem (B.add_mem (B.add_mem (B.smul_mem _ (x.val.val 0).property)
      (B.smul_mem _ (x.val.val 1).property)) (B.smul_mem _ (x.val.val 2).property))
      (B.smul_mem _ (x.val.val 3).property)
  have inj : Function.Injective (combine D B) := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rw [← recover D B x i,← recover D B y i,e]
  have le := Submodule.finrank_mono sub
  rwa [LinearMap.finrank_range_of_inj inj] at le

end
end High39.Growth
