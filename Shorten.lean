module

public import Reduction

@[expose] public section

/-! Equality in coordinate-product growth survives shortening at any
active label. Each step removes just one projective multiplier point.
This lets us keep six prescribed points active while shortening to a pencil. -/
namespace Projection44
open Module MMRank
noncomputable section

variable {K I X : Type*} [Field K] [Fintype I]

def active (D : Submodule K (I → K)) (i : I) : Prop := ∃ w ∈ D, w i ≠ 0
def cut (D : Submodule K (I → K)) (i : I) :=
  (coordinateEval D i).ker.map D.subtype

omit [Fintype I] in
theorem mem_cut (D : Submodule K (I → K)) (i : I) (w : I → K) :
    w ∈ cut D i ↔ w ∈ D ∧ w i = 0 := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v.property,hv⟩
  · rintro ⟨hw,hz⟩
    exact ⟨⟨w,hw⟩,hz,rfl⟩

theorem dim_cut (D : Submodule K (I → K)) (i : I) (hi : active D i) :
    finrank K (cut D i) + 1 = finrank K D := by
  rw [cut,Submodule.finrank_map_subtype_eq]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero ((coordinateEval_ne_zero_iff D i).mpr hi)

theorem cut_product (M D : Submodule K (I → K)) (hm : finrank K M = 3)
    (h1 : (1 : I → K) ∈ M) (hd : 3 ≤ finrank K D)
    (hnz : ∀ m ∈ M, ∀ w ∈ D, m*w = 0 → m = 0 ∨ w = 0)
    (he : finrank K (M*D) = finrank K D + 2) (i : I) (hi : active D i) :
    M * cut D i = cut (M*D) i ∧
    finrank K (M * cut D i) = finrank K (cut D i) + 2 := by
  have hl : D ≤ M*D := le_mul_of_one_mem _ _ h1
  obtain ⟨w,hw,hw0⟩ := hi
  have dc := dim_cut D i ⟨w,hw,hw0⟩
  have ec := dim_cut (M*D) i ⟨w,hl hw,hw0⟩
  have sub : M*cut D i ≤ cut (M*D) i := by
    apply Submodule.mul_le.mpr
    intro x hx y hy
    obtain ⟨hy',hz⟩ := (mem_cut D i y).mp hy
    exact (mem_cut _ _ _).mpr ⟨Submodule.mul_mem_mul hx hy',by rw [Pi.mul_apply,hz,mul_zero]⟩
  have growth := coordinate_product_growth_of_noZeroDivisors M (cut D i)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (fun m hm v hv => hnz m hm v ((mem_cut D i v).mp hv).1)
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  exact ⟨eq,by rw [eq]; omega⟩

omit [Fintype I] in
theorem survives (M D : Submodule K (I → K)) (h1 : (1 : I → K) ∈ M)
    (i j : I) (eq : M * cut D i = cut (M*D) i) (hj : active D j)
    (hn : ¬active (cut D i) j) : ∀ m ∈ M, m i = m j := by
  intro m hm
  obtain ⟨w,hw,hw0⟩ := hj
  have vanish : M * cut D i ≤ (LinearMap.proj j : (I → K) →ₗ[K] K).ker := by
    apply Submodule.mul_le.mpr
    intro x _ y hy
    have hz : y j = 0 := by_contra (fun h => hn ⟨y,hy,h⟩)
    change x j * y j = 0
    rw [hz,mul_zero]
  rw [eq] at vanish
  have hc : m*w - (m i) • w ∈ cut (M*D) i := by
    apply (mem_cut _ _ _).mpr
    refine ⟨Submodule.sub_mem _ (Submodule.mul_mem_mul hm hw)
      (Submodule.smul_mem _ _ (le_mul_of_one_mem M D h1 hw)),?_⟩
    simp
  have hz : m j * w j - m i * w j = 0 := vanish hc
  exact (mul_right_cancel₀ hw0 (sub_eq_zero.mp hz)).symm

theorem shorten (M : Submodule K (I → K)) (hm : finrank K M = 3)
    (h1 : (1 : I → K) ∈ M) (U : I → X)
    (sep : ∀ i j, (∀ m ∈ M, m i = m j) → U i = U j)
    (A : Set I) (ha : A.ncard ≤ 6)
    (D : Submodule K (I → K)) (hd : 2 ≤ finrank K D)
    (hnz : ∀ m ∈ M, ∀ w ∈ D, m*w = 0 → m = 0 ∨ w = 0)
    (he : finrank K (M*D) = finrank K D + 2) (live : ∀ i ∈ A, active D i)
    (big : finrank K D + 4 ≤ (U '' {i | active D i}).ncard) :
    ∃ N : Submodule K (I → K), N ≤ D ∧ finrank K N = 2 ∧
      finrank K (M*N) = 4 ∧ ∀ i ∈ A, active N i := by
  classical
  generalize hr : finrank K D = r
  induction r using Nat.strong_induction_on generalizing D with
  | h r ih =>
    by_cases eq : finrank K D = 2
    · exact ⟨D,le_rfl,eq,by omega,live⟩
    have hex : ∃ i, active D i ∧ U i ∉ U '' A := by
      by_contra! h
      have sub : U '' {i | active D i} ⊆ U '' A := by
        rintro _ ⟨i,hi,rfl⟩
        exact h i hi
      have le := Set.ncard_le_ncard sub ((Set.toFinite A).image U)
      have cap := (Set.ncard_image_le (s := A) (f := U)).trans ha
      omega
    obtain ⟨i,hi,miss⟩ := hex
    obtain ⟨prod,dim⟩ := cut_product M D hm h1 (by omega) hnz he i hi
    have old (j : I) (hj : active D j) : active (cut D i) j ∨ U i = U j :=
      or_iff_not_imp_left.mpr (fun h => sep i j (survives M D h1 i j prod hj h))
    have keep (j : I) (hj : j ∈ A) : active (cut D i) j :=
      (old j (live j hj)).resolve_right (fun h => miss ⟨j,hj,h.symm⟩)
    have sub : U '' {j | active D j} ⊆ insert (U i) (U '' {j | active (cut D i) j}) := by
      rintro _ ⟨j,hj,rfl⟩
      rcases old j hj with h|h
      · exact Set.mem_insert_of_mem _ ⟨j,h,rfl⟩
      · exact Or.inl h.symm
    have bound := (Set.ncard_le_ncard sub (((Set.toFinite _).image U).insert _)).trans
      (Set.ncard_insert_le _ _)
    have dc := dim_cut D i hi
    have le : cut D i ≤ D := fun v hv => ((mem_cut _ _ v).mp hv).1
    obtain ⟨N,hn,h2,h4,hall⟩ := ih (finrank K (cut D i)) (by omega) (cut D i) (by omega)
      (fun m hm v hv => hnz m hm v (le hv)) dim keep (by omega) rfl
    exact ⟨N,hn.trans le,h2,h4,hall⟩

end
end Projection44
