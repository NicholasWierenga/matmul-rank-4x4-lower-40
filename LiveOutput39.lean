module

public import ActiveSix39

@[expose] public section

/-! On each saturated component a live multiplier acts by a
nonzero scalar. Every output on the lifted space is therefore
an output measured at that live row. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Growth
variable {v : V K}


namespace Varying
variable [Infinite K] (A : Varying a η S v)
include A

theorem live_output (live : Live a η r) :
    (lifted a η S v).map (gammaOut a) ≤ (lifted a η S v).map (answer a η r) := by
  let E := sat a η S v
  let L := lifted a η S v
  have sub : E ≤ (L.map (answer a η r)).comap (gammaOut a) := by
    rw [← (coordinateComponents_direct E).2]
    apply iSup_le
    rintro ⟨_,i,rfl⟩ y hy
    obtain ⟨ey,supp⟩ := mem_coordinateSection.mp hy
    have sc : words a η r * y = words a η r i • y := by
      funext j
      by_cases hj : j ∈ coordinateComponent E i
      · have eq := A.constant_parts A.proper i j hj i (mem_coordinateComponent_self E i)
          _ (words_mem a η r)
        rw [Pi.mul_apply,Pi.smul_apply,eq,smul_eq_mul]
      rw [Pi.mul_apply,Pi.smul_apply,supp _ hj,mul_zero,smul_zero]
    refine ⟨(words a η r i)⁻¹ • y,Submodule.smul_mem L _ (sat_le ey),?_⟩
    change gammaOut a (words a η r * ((words a η r i)⁻¹ • y)) = gammaOut a y
    rw [mul_smul_comm,sc,inv_smul_smul₀ (live i)]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,b,hb,rfl⟩ := Submodule.mem_sup.mp (A.full.ge hx)
  obtain ⟨u,hu⟩ := unit_row A.window.prep
  have z : gammaOut a (words a η u * b) = 0 := quiet_iff.mp (base_quiet A.window.prep hb) _
  rw [hu,one_mul] at z
  rw [map_add,z,add_zero]
  exact sub hy

theorem include_base : lifted a η S v ≤ enlarged a η (sat a η S v) := by
  rw [← A.full]
  refine sup_le le_sup_left (le_trans ?_ le_sup_right)
  apply le_trans _ (le_mul_of_one_mem (Rank344.M a η) (masked a (sat a η S v)) A.window.prep.h1)
  exact fun _ hx => mem_coordinateSection.mpr
    ⟨beta_sub a η hx,fun i h => (h (A.no_missing i)).elim⟩

end Varying
end
end Length39
