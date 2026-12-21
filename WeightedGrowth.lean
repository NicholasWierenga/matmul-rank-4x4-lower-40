module

public import OrbitCode

@[expose] public section

/-! A conic presentation of the three-dimensional factor
then identifies its extremal product as a weighted evaluation code. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]


variable (t w : I → K) (M Z B : Submodule K (I → K))

theorem weighted_growth (ht : Function.Injective t)
    (hw : ∀ i, w i ≠ 0) (m0 : w ∈ M) (m1 : t*w ∈ M) (m2 : t*(t*w) ∈ M)
    (hz : finrank K Z = 10) (hb : finrank K B = 12) (sub : M*Z ≤ B)
    (no : ∀ m ∈ M, ∀ b ∈ B, m*b = 0 → m = 0 ∨ b = 0)
    (count : 2 ≤ Fintype.card I) (live : ∀ i, ∃ x ∈ B, x i ≠ 0) :
    ∃ f : I → K, (∀ i, f i ≠ 0) ∧ carries t f B := by
  let A := Z.map (times w)
  have hi : Function.Injective ((times w).domRestrict Z) := by
    intro x y h
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ (hw i) (congrFun h i)
  have dim : finrank K A = 10 := by
    unfold A
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj hi,hz]
  have upper : grow (times t) (grow (times t) A) ≤ B := by
    have a0 : A ≤ B := by
      rintro _ ⟨z,zs,rfl⟩
      exact sub (Submodule.mul_mem_mul m0 zs)
    have a1 : A.map (times t) ≤ B := by
      rintro _ ⟨_,⟨z,zs,rfl⟩,rfl⟩
      change t*(w*z) ∈ B
      rw [← mul_assoc]
      exact sub (Submodule.mul_mem_mul m1 zs)
    apply sup_le (sup_le a0 a1)
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨x,hx,_,⟨_,⟨z,hz',rfl⟩,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    apply B.add_mem (a1 ⟨x,hx,rfl⟩)
    change t*(t*(w*z)) ∈ B
    rw [← mul_assoc t w,← mul_assoc]
    exact sub (Submodule.mul_mem_mul m2 hz')
  apply orbit_code _ _ _ dim hb upper _ live
  intro i x hx he
  have hn : t*w - t i • w ≠ 0 := by
    intro hz'
    have big : 1 < (Set.univ : Set I).ncard := by
      rw [Set.ncard_univ,Nat.card_eq_fintype_card]; exact count
    obtain ⟨j,_,hj⟩ := Set.exists_ne_of_one_lt_ncard big i
    exact hj (ht (mul_right_cancel₀ (hw j) (congrFun (sub_eq_zero.mp hz') j)))
  apply (no _ (M.sub_mem m1 (M.smul_mem (t i) m0)) x hx _).resolve_left hn
  funext j
  have zero : t j*x j - t i*x j = 0 := congrFun he j
  change (t j*w j - t i*w j) * x j = 0
  linear_combination w j * zero

omit [Fintype I] in
theorem conic_weights (u : I → Three K) (repr : onConic u t)
    (rows : ∀ φ : Three K →ₗ[K] K, (fun i => φ (u i)) ∈ M) :
    ∃ w : I → K, (∀ i, w i ≠ 0) ∧ w ∈ M ∧ t*w ∈ M ∧ t*(t*w) ∈ M := by
  obtain ⟨A,ha,h⟩ := repr
  choose r hr he using h
  have inM (k : Fin 3) : (fun i => r i * quad (t i) k) ∈ M := by
    let L := (LinearMap.proj k).comp A⁻¹.mulVecLin
    have eq (i : I) : L (u i) = r i * quad (t i) k := by
      change (A⁻¹ *ᵥ u i) k = _
      rw [he,mulVec_smul,mulVec_mulVec,Matrix.nonsing_inv_mul A
        (isUnit_iff_ne_zero.mpr ha),one_mulVec]
      rfl
    simpa only [eq] using rows L
  refine ⟨r,hr,?_,?_,?_⟩
  · simpa [quad] using inM 0
  · have e : (fun i => r i * quad (t i) 1) = t*r := by
      funext i; simp [quad,mul_comm]
    rw [← e]
    exact inM 1
  · have e : (fun i => r i * quad (t i) 2) = t*(t*r) := by
      funext i; simp [quad];ring
    rw [← e]
    exact inM 2

end
end Rank39
