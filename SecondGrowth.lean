module

public import LargeZ

@[expose] public section

/-! Growth through one more product gives enough distinct coordinates
to use the conic contradiction without counting repeated labels. -/
namespace Rank38
open MMRank Matrix Module Projection44
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

theorem cut_left (M D : Submodule K (I → K)) (hm : finrank K M = 3)
    (h1 : (1 : I → K) ∈ M) (hd : 0 < finrank K D)
    (hnz : ∀ m ∈ M, ∀ w ∈ D, m*w = 0 → m = 0 ∨ w = 0)
    (he : finrank K (M*D) = finrank K D + 2) (i : I) (hi : active D i) :
    cut M i * D = cut (M*D) i := by
  have hl : D ≤ M*D := le_mul_of_one_mem _ _ h1
  obtain ⟨w,hw,hw0⟩ := hi
  have dc := dim_cut M i ⟨1,h1,one_ne_zero⟩
  have ec := dim_cut (M*D) i ⟨w,hl hw,hw0⟩
  have sub : cut M i * D ≤ cut (M*D) i := by
    apply Submodule.mul_le.mpr
    intro x hx y hy
    obtain ⟨hx',hz⟩ := (mem_cut M i x).mp hx
    exact (mem_cut _ _ _).mpr ⟨Submodule.mul_mem_mul hx' hy,by rw [Pi.mul_apply,hz,zero_mul]⟩
  have growth := coordinate_product_growth_of_noZeroDivisors (cut M i) D
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp hd)
    (fun m hm => hnz m ((mem_cut M i m).mp hm).1)
  exact Submodule.eq_of_le_of_finrank_le sub (by omega)

omit [Fintype I] in
theorem transfer_coordinate (M D : Submodule K (I → K))
    (h1 : (1 : I → K) ∈ M) (i j : I) (hi : active D i)
    (hij : ∀ m ∈ M, m i = m j)
    (hc : cut M i * D = cut (M*D) i) :
    ∀ z ∈ M*(M*D), z i = 0 → z j = 0 := by
  have vanish : cut (M*D) i ≤ (LinearMap.proj j : (I → K) →ₗ[K] K).ker := by
    rw [← hc]
    apply Submodule.mul_le.mpr
    intro m hm w _
    obtain ⟨hm',hz⟩ := (mem_cut _ _ _).mp hm
    change m j * w j = 0
    rw [← hij m hm',hz,zero_mul]
  obtain ⟨w,hw,hw0⟩ := hi
  have sub : M*(M*D) ≤ (w i • (LinearMap.proj j : (I → K) →ₗ[K] K) -
      w j • LinearMap.proj i).ker := by
    apply Submodule.mul_le.mpr
    intro m hm v hv
    have hv' : w i • v - v i • w ∈ cut (M*D) i := by
      apply (mem_cut _ _ _).mpr
      refine ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hv)
        (Submodule.smul_mem _ _ (le_mul_of_one_mem M D h1 hw)),?_⟩
      simp [mul_comm]
    have h : w i * v j - v i * w j = 0 := vanish hv'
    change w i * (m j * v j) - w j * (m i * v i) = 0
    rw [hij m hm]
    linear_combination m j * h
  intro z hz hi
  have h : w i*z j - w j*z i = 0 := sub hz
  rw [hi,mul_zero,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hw0

abbrev label (M : Submodule K (I → K)) (i : I) : M → K := fun x => x.val i

theorem count_classes (M D : Submodule K (I → K)) (hm : finrank K M = 3)
    (h1 : (1 : I → K) ∈ M) (hd : 0 < finrank K D)
    (hnz : ∀ m ∈ M, ∀ w ∈ D, m*w = 0 → m = 0 ∨ w = 0)
    (hnz' : ∀ m ∈ M, ∀ w ∈ M*D, m*w = 0 → m = 0 ∨ w = 0)
    (he : finrank K (M*D) = finrank K D + 2) :
    finrank K D + 4 ≤ (label M '' {i | active D i}).ncard := by
  classical
  let A := label M '' {i | active D i}
  let : Fintype A := (Set.toFinite {i | active D i} |>.image (label M)).fintype
  have rep (i : A) : ∃ j, active D j ∧ label M j = i.val := i.property
  choose v hv heq using rep
  let E := M*(M*D)
  let φ : E →ₗ[K] (A → K) := LinearMap.pi (fun i => (LinearMap.proj (v i)).comp E.subtype)
  have inj : Function.Injective φ := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    apply Subtype.ext
    funext j
    by_cases hj : active D j
    · let i : A := ⟨label M j,⟨j,hj,rfl⟩⟩
      have eq (m : I → K) (h : m ∈ M) : m (v i) = m j := congrFun (heq i) ⟨m,h⟩
      exact transfer_coordinate M D h1 _ _ (hv i) eq (cut_left M D hm h1 hd hnz he _ (hv i))
        z.val z.property (congrFun hz i)
    have sub : E ≤ (LinearMap.proj j : (I → K) →ₗ[K] K).ker := by
      apply Submodule.mul_le.mpr
      intro x _ y hy
      have h : M*D ≤ (LinearMap.proj j : (I → K) →ₗ[K] K).ker := by
        apply Submodule.mul_le.mpr
        intro _ _ w hw
        have he : w j = 0 := by_contra (fun h => hj ⟨w,hw,h⟩)
        rw [LinearMap.mem_ker,LinearMap.proj_apply,Pi.mul_apply,he,mul_zero]
      change x j * y j = 0
      rw [show y j = 0 from h hy,mul_zero]
    exact sub z.property
  have upper := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at upper
  have lower := coordinate_product_growth_of_noZeroDivisors M (M*D)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega)) hnz'
  apply le_trans _ upper
  unfold E
  omega

theorem strict_second [Infinite K] (p : I → P3 K) (A : Set I) (ha : A.ncard ≤ 6)
    (off : detects p A) (w : P3 K →ₗ[K] (I → K)) (hw : Function.Injective w)
    (hv : ∀ a i, w a i = a ⬝ᵥ p i) (h1 : (1 : I → K) ∈ w.range)
    (D : Submodule K (I → K)) (hd : 2 ≤ finrank K D)
    (live : ∀ i ∈ A, active D i)
    (hnz : ∀ m ∈ w.range, ∀ y ∈ D, m*y = 0 → m = 0 ∨ y = 0)
    (hnz' : ∀ m ∈ w.range, ∀ y ∈ w.range*D, m*y = 0 → m = 0 ∨ y = 0) :
    finrank K D + 3 ≤ finrank K (w.range*D) := by
  have hm : finrank K w.range = 3 := by rw [LinearMap.finrank_range_of_inj hw]; simp [P3]
  have h := coordinate_product_growth_of_noZeroDivisors w.range D
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega)) hnz
  by_contra! he
  have eq : finrank K (w.range*D) = finrank K D + 2 := by omega
  have big := count_classes _ _ hm h1 (by omega) hnz hnz' eq
  have sep : ∀ i j : I, (∀ m ∈ w.range, m i = m j) → label w.range i = label w.range j :=
    fun _ _ hi => funext (fun m => hi _ m.property)
  obtain ⟨N,hN,h2,h4,liveN⟩ := shorten _ hm h1 _ sep A ha D hd hnz eq live big
  exact conic_contradiction _ _ off w hw hv _ h2 h4 liveN
    (fun m hm x hx => hnz m hm x (hN hx))

end
end Rank38
