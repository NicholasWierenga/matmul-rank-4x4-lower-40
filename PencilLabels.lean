module

public import FiveRequired

@[expose] public section

/-! Equality in a three-by-two product excludes three distinct
active evaluation directions on a line. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

theorem cut_product_two [IsAlgClosed K] (M D : Submodule K (I → K)) (hm : finrank K M = 3)
    (h1 : (1 : I → K) ∈ M) (hd : 2 ≤ finrank K D)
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


variable (M D : Submodule K (I → K))

omit [Fintype I] in
theorem cut_multiplier (one : (1 : I → K) ∈ M) (i j : I)
    (ne : label M i ≠ label M j) : active (cut M i) j := by
  by_contra bad
  apply ne
  funext x
  have h : x.val - x.val i • (1 : I → K) ∈ cut M i := by
    rw [mem_cut]
    exact ⟨M.sub_mem x.property (M.smul_mem _ one),by simp⟩
  have eq : x.val j - x.val i * 1 = 0 := by
    by_contra hn
    exact bad ⟨_,h,hn⟩
  rw [mul_one,sub_eq_zero] at eq
  exact eq.symm

variable [IsAlgClosed K] (hm : finrank K M = 3) (hd : finrank K D = 2)
variable (one : (1 : I → K) ∈ M)
variable (nz : ∀ x ∈ M, ∀ y ∈ D, x*y = 0 → x = 0 ∨ y = 0)
variable (he : finrank K (M*D) = 4)
include hm hd one nz he

theorem separate_pair (i j : I) (hi : active D i) (hj : active D j)
    (ne : label M i ≠ label M j) : active (cut D i) j := by
  by_contra h
  have eq := (cut_product_two M D hm one (by omega) nz (by omega) i hi).1
  have all := survives M D one i j eq hj h
  exact ne (funext (fun x => all _ x.property))

theorem at_most_two_labels (m : I → K) (mm : m ∈ M) (mn : m ≠ 0)
    (i j k : I) (hi : active D i) (hj : active D j) (hk : active D k)
    (ei : m i = 0) (ej : m j = 0) (ek : m k = 0)
    (ij : label M i ≠ label M j) (ik : label M i ≠ label M k) (jk : label M j ≠ label M k) :
    False := by
  have live := separate_pair M D hm hd one nz he i j hi hj ij
  have sub := le_mul_of_one_mem M D one
  have l1 : active (M*D) i := by
    obtain ⟨w,hw,hn⟩ := hi
    exact ⟨w,sub hw,hn⟩
  have l2 : active (cut (M*D) i) j := by
    obtain ⟨w,hw,hn⟩ := live
    rw [mem_cut] at hw
    exact ⟨w,(mem_cut _ _ _).mpr ⟨sub hw.1,hw.2⟩,hn⟩
  have d1 := dim_cut _ _ l1
  have d2 := dim_cut _ _ l2
  let T := (LinearMap.mulLeft K m).domRestrict D
  have ti : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro d h
    exact Subtype.ext ((nz m mm _ d.property h).resolve_left mn)
  have le : T.range ≤ cut (cut (M*D) i) j := by
    rintro _ ⟨x,rfl⟩
    change m*x.val ∈ _
    rw [mem_cut,mem_cut,Pi.mul_apply,Pi.mul_apply,ei,ej,zero_mul,zero_mul]
    exact ⟨⟨Submodule.mul_mem_mul mm x.property,rfl⟩,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le le (by rw [LinearMap.finrank_range_of_inj ti];omega)
  obtain ⟨x,hx,xn⟩ := cut_multiplier M one _ _ ik
  obtain ⟨y,hy,yn⟩ := separate_pair M D hm hd one nz he j k hj hk jk
  rw [mem_cut] at hx hy
  have mem : x*y ∈ cut (cut (M*D) i) j := by
    rw [mem_cut,mem_cut,Pi.mul_apply,Pi.mul_apply,hx.2,hy.2,zero_mul,mul_zero]
    exact ⟨⟨Submodule.mul_mem_mul hx.1 hy.1,rfl⟩,rfl⟩
  obtain ⟨z,hz⟩ := eq.ge mem
  have e : m k * z.val k = x k*y k := congrFun hz k
  rw [ek,zero_mul] at e
  exact mul_ne_zero xn yn e.symm

end
end Five39
