module

public import PencilRestriction

@[expose] public section

/-! Projection along a label direction onto the hyperplane
orthogonal to a singular input row. -/
namespace Moving39
open MMRank Matrix Module Projection44
noncomputable section
variable {K : Type*} [Field K]
variable (p q : V K)

def along : V K →ₗ[K] V K :=
  LinearMap.id - (dotProductBilin K K p).smulRight ((p ⬝ᵥ q)⁻¹ • q)

theorem along_apply (f : V K) :
    along p q f = f - ((p ⬝ᵥ f) / (p ⬝ᵥ q)) • q := by
  change f - (p ⬝ᵥ f) • (p ⬝ᵥ q)⁻¹ • q = _
  rw [smul_smul,div_eq_mul_inv]

theorem along_mem (hn : p ⬝ᵥ q ≠ 0) (f : V K) :
    along p q f ∈ coordinateHyperplane p := by
  change p ⬝ᵥ along p q f = 0
  rw [along_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]

theorem along_fix {f : V K} (h : f ∈ coordinateHyperplane p) : along p q f = f := by
  rw [along_apply,show p ⬝ᵥ f = 0 from h,zero_div,zero_smul,sub_zero]

theorem along_kill (hn : p ⬝ᵥ q ≠ 0) : along p q q = 0 := by
  rw [along_apply,div_self hn,one_smul,sub_self]

theorem equal_image (r f : V K) (hn : p ⬝ᵥ q ≠ 0) (t : K) (tn : t ≠ 0)
    (h : V K) (hz : h ≠ 0) (a : h ∈ Submodule.span K {along p r f})
    (b : h ∈ Submodule.span K {along p r (f+t • q)}) (fn : along p q f ≠ 0) :
    h ∈ Submodule.span K {along p q f} := by
  let L := Submodule.span K {h}
  have e (s : V K) (hs : h ∈ Submodule.span K {s}) : s ∈ L := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hs
    have cn : c ≠ 0 := fun he => hz (by rw [← hc,he,zero_smul])
    exact Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← hc,inv_smul_smul₀ cn]⟩
  have m := e _ a
  have n := e _ b
  rw [map_add,map_smul] at n
  have j : along p r q ∈ L := (Submodule.smul_mem_iff _ tn).mp ((L.add_mem_iff_right m).mp n)
  have v : along p q f ∈ L := by
    rw [← along_fix p r (along_mem p q hn f)]
    rw [along_apply p q,map_sub,map_smul]
    exact L.sub_mem m (L.smul_mem _ j)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp v
  have cn : c ≠ 0 := fun he => fn (by rw [← hc,he,zero_smul])
  exact Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← hc,inv_smul_smul₀ cn]⟩

theorem line_of_kill (r : V K) (kill : ∀ x : V K, x ⬝ᵥ p = 0 → x ⬝ᵥ r = 0) :
    r ∈ Submodule.span K {p} := by
  by_contra out
  obtain ⟨φ,nz,hs⟩ := Submodule.exists_le_ker_of_notMem out
  let x := (dotProductEquiv K (Fin 4)).symm φ
  have eq (y : V K) : x ⬝ᵥ y = φ y :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply φ) y
  exact nz ((eq _).symm.trans (kill x (by rw [eq];exact hs (Submodule.subset_span (Set.mem_singleton _)))))

end
end Moving39
