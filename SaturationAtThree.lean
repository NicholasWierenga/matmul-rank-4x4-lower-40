module

public import ExactKernel

@[expose] public section

/-! If only three dimensions survive all six equations, the
remaining error space is invariant. The whole product then splits
as an invariant sum. -/
namespace High39.Growth
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {M : Submodule K (I → K)}
variable (D : FourLabels M) (B : Submodule K (I → K))

abbrev part := B.map (LinearMap.mulLeft K (D.w 0))

omit [Fintype I] in
theorem part_dim (db : finrank K B = 12)
    (nz : ∀ x ∈ M, ∀ y ∈ B, x*y = 0 → x = 0 ∨ y = 0) :
    finrank K (part D B) = 12 := by
  have ne : D.w 0 ≠ 0 := by
    intro h
    have e := D.eval 0 0
    simp [h] at e
  have inj : Function.Injective ((LinearMap.mulLeft K (D.w 0)).domRestrict B) := by
    intro x y xy
    apply Subtype.ext
    exact sub_eq_zero.mp ((nz _ (D.mem 0) _ (B.sub_mem x.property y.property)
      (by rw [mul_sub];exact sub_eq_zero.mpr xy)).resolve_left ne)
  rw [part,← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj,db]

omit [Fintype I] in
theorem hidden_stable (eq : (relation D B).range = hidden D B) :
    M * hidden D B ≤ hidden D B := by
  apply Submodule.mul_le.mpr
  intro m hm y hy
  obtain ⟨p,q,r,s,rfl⟩ := D.span m hm
  let z : hidden D B := ⟨y,hy⟩
  have h0 : D.w 0 * y = 0 := hy.2
  have h1 : D.w 1 * y ∈ hidden D B := by
    apply eq.le
    refine ⟨(z,0,0),?_⟩
    change D.w 1 * y + D.w 2 * 0 + D.w 3 * 0 = _
    rw [mul_zero,mul_zero,add_zero,add_zero]
  have h2 : D.w 2 * y ∈ hidden D B := by
    apply eq.le
    refine ⟨(0,z,0),?_⟩
    change D.w 1 * 0 + D.w 2 * y + D.w 3 * 0 = _
    rw [mul_zero,mul_zero,zero_add,add_zero]
  have h3 : D.w 3 * y ∈ hidden D B := by
    apply eq.le
    refine ⟨(0,0,z),?_⟩
    change D.w 1 * 0 + D.w 2 * 0 + D.w 3 * y = _
    rw [mul_zero,mul_zero,zero_add,zero_add]
  rw [add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
    h0,smul_zero,zero_add]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ q h1)
    (Submodule.smul_mem _ r h2)) (Submodule.smul_mem _ s h3)

private theorem saturation_numbers {p q r s t u v w : ℕ}
    (hp : 9 ≤ p) (hq : q ≤ 3) (pair : r+q=p) (sum : s+t = u+(u+u))
    (pr : r ≤ t) (hid : u ≤ s) (dp : v = 12) (cap : v ≤ w) (bound : w+u=15) :
    u = 3 ∧ s ≤ u ∧ w ≤ v := by omega

theorem saturation (one : (1 : I → K) ∈ M) (live : ∀ i, active B i)
    (nz : ∀ x ∈ M, ∀ y ∈ B, x*y = 0 → x = 0 ∨ y = 0)
    (db : finrank K B = 12) (dim : finrank K (M*B) = 15)
    (low : finrank K (conductor B M) ≤ 3) :
    finrank K (hidden D B) = 3 ∧ (relation D B).range = hidden D B ∧
    (M*B).map (LinearMap.mulLeft K (D.w 0)) = part D B := by
  have d1 := partial_dim D B live dim db
  have d2 := (exact_bound D B).trans low
  have pair := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=partials D B) (V₂:=Triple (hidden D B)) (errors D B)
  have rel := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=Triple (hidden D B)) (V₂:=I → K) (relation D B)
  have tripleDim : finrank K (Triple (hidden D B)) =
      finrank K (hidden D B) + (finrank K (hidden D B) + finrank K (hidden D B)) := by
    unfold Triple
    rw [Module.finrank_prod,Module.finrank_prod]
  have sum := rel.trans tripleDim
  have pr := Submodule.finrank_mono (syzygy D B)
  have hidden_le := Submodule.finrank_mono (hidden_sub D B)
  have dp := part_dim D B db nz
  have sub : part D B ≤ (M*B).map (LinearMap.mulLeft K (D.w 0)) :=
    Submodule.map_mono (le_mul_of_one_mem _ _ one)
  have cap := Submodule.finrank_mono sub
  have bound := count_kernel (LinearMap.mulLeft K (D.w 0)) (M*B)
  rw [dim] at bound
  obtain ⟨dimH,eqH,eqP⟩ := saturation_numbers d1 d2 pair sum pr hidden_le dp cap bound
  exact ⟨dimH,(Submodule.eq_of_le_of_finrank_le (hidden_sub D B) eqH).symm,
    (Submodule.eq_of_le_of_finrank_le sub eqP).symm⟩

theorem stable_of_small (hm : finrank K M = 4) (one : (1 : I → K) ∈ M) (live : ∀ i, active B i)
    (nz : ∀ x ∈ M, ∀ y ∈ B, x*y = 0 → x = 0 ∨ y = 0)
    (db : finrank K B = 12) (dim : finrank K (M*B) = 15)
    (low : finrank K (conductor B M) ≤ 3) : M * (M*B) ≤ M*B := by
  obtain ⟨D⟩ := labels (M:=M) (by assumption) one
  obtain ⟨_,eq,eq'⟩ := saturation D B one live nz db dim low
  have hidden_le : hidden D B ≤ M*B := inf_le_left
  have sum : M*B ≤ B ⊔ hidden D B := by
    intro y hy
    have he := eq'.le (Submodule.mem_map_of_mem (f:=LinearMap.mulLeft K (D.w 0)) hy)
    obtain ⟨z,hz,h⟩ := he
    refine Submodule.mem_sup.mpr ⟨z,hz,y-z,⟨Submodule.sub_mem _ hy
      (le_mul_of_one_mem M B one hz),?_⟩,add_sub_cancel _ _⟩
    change D.w 0 * (y-z) = 0
    rw [mul_sub]
    exact sub_eq_zero.mpr h.symm
  apply Submodule.mul_le.mpr
  intro x hx y hy
  obtain ⟨b,hb,z,hz,rfl⟩ := Submodule.mem_sup.mp (sum hy)
  rw [mul_add]
  exact Submodule.add_mem _ (Submodule.mul_mem_mul hx hb)
    (hidden_le (hidden_stable D B eq (Submodule.mul_mem_mul hx hz)))

end
end High39.Growth
