module

public import ProductLower40

@[expose] public section

/-! Adjoining the fourth multiplier spends one product dimension for
each projected conductor direction lost on the full space. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K}

theorem full_orth (a : Square K I) (η : V K) :
    Rank344.M a η * a.toCoefficients.gamma.range ≤ coordinateOrthogonal (B0 a η) := by
  apply (le_coordinateOrthogonal_mul_iff _ _ _).mp
  rw [coordinateOrthogonal_mul]
  intro w hw
  apply mem_conductor.mpr
  intro m hm
  apply Submodule.mem_orthogonalBilin.mpr
  intro y hy
  have h := a.restricted_triple_sum_eq_zero (coordinateHyperplane η) hm hy hw
  simpa only [dotProductBilin,LinearMap.coe_mk,AddHom.coe_mk,dotProduct,Pi.mul_apply,
    mul_assoc,mul_left_comm,mul_comm] using h

theorem enlarged_orth (m : I → K) (hm : m ∈ Rank344.M a η) :
    (Projection44.enlarged a η J m).range ≤ orth3 a η J := by
  rintro _ ⟨⟨C,d⟩,rfl⟩
  rw [orth3,coordinateOrthogonal_mul,mem_conductor]
  intro x hx
  change x * (a.toCoefficients.gamma C + m * d.val) ∈ _
  rw [mul_add,mul_left_comm x m d.val]
  apply Submodule.add_mem
  · exact g_orth a η J (Submodule.mul_mem_mul hx ⟨C,rfl⟩)
  exact full_orth a η (Submodule.mul_mem_mul hm (mem_conductor.mp d.property x hx))

theorem extra_product (fr : Frame a η J R) (hr : Fintype.card I = 39) :
    finrank K (M3 a η J * B0 a η) + finrank K (D3 a η J) ≤
      23 + finrank K (Rank344.D a η) := by
  obtain ⟨m,hm,he⟩ := fourth a η J fr.hη (rows_inj J R fr.hR)
  have hi := Submodule.finrank_mono (enlarged_orth (J:=J) m hm)
  rw [orth3,finrank_coordinateOrthogonal,hr] at hi
  have low := enlarged_size a η J m he
  have cap := Submodule.finrank_le (M3 a η J * B0 a η)
  rw [Module.finrank_fintype_fun_eq_card,hr] at cap
  omega

theorem product_upper (a : Square K I) (η : V K) (hr : Fintype.card I = 39) :
    finrank K (allProducts a η) ≤ 23 := by
  have cap := Submodule.finrank_mono (a.restricted_product_le_orthogonal (coordinateHyperplane η))
  rw [finrank_coordinateOrthogonal,a.finrank_range_gamma,hr,Fintype.card_fin] at cap
  exact cap

theorem projected_budget (fr : Frame a η J R) (hr : Fintype.card I = 39) :
    6 ≤ finrank K (D3 a η J) + finrank K (Z3 a η J) ∧
    10 + 8 * finrank K (projected a η J) ≤ 3 * finrank K (M3 a η J * B0 a η) ∧
    finrank K (M3 a η J * B0 a η) ≤ 23 ∧ finrank K (projected a η J) ≤ 7 := by
  have lo := (budget a η J fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz).1
  have high := chart_upper a η J fr.hη
  have h := projected_strict a η J fr.hη fr.hreg R fr.hR fr.hnz
  have sub : M3 a η J * B0 a η ≤ allProducts a η :=
    Submodule.mul_le.mpr fun _ hm _ hy => Submodule.mul_mem_mul (M_sub a η J hm) hy
  have := (Submodule.finrank_mono sub).trans (product_upper a η hr)
  omega

end
end Length39.Small

#print axioms Length39.Small.extra_product
#print axioms Length39.Small.projected_budget
