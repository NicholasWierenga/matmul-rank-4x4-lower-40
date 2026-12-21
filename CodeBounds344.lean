module

public import CodeShift344

@[expose] public section

/-! On a global conic, the products of overlapping second words
are orthogonal to the overlapping tests. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

namespace Conic
open Two

variable (M N B : Code K I) (p s : I → K)

omit [Fintype I] in
theorem prior2_into (pn : ∀ i, p i ≠ 0) (span : ∀ m ∈ M, ∃ x y z : K,
    m = x • p + y • (p*s) + z • (p*s*s)) :
    (prior (prior B s) s).map (LinearMap.mulLeft K p⁻¹) ≤ conductor B M := by
  rintro _ ⟨w,hw,rfl⟩
  rw [mem_conductor]
  intro m hm
  obtain ⟨x,y,z,rfl⟩ := span m hm
  change (x • p + y • (p*s) + z • (p*s*s)) * (p⁻¹ * w) ∈ B
  have eq : p * p⁻¹ = 1 := by
    funext i
    exact mul_inv_cancel₀ (pn i)
  rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
    ← mul_assoc p,eq,one_mul,
    show p*s*(p⁻¹*w)=s*w by rw [mul_comm p, mul_assoc,← mul_assoc p,eq,one_mul],
    show p*s*s*(p⁻¹*w)=s*(s*w) by
      rw [mul_comm (p*s),mul_assoc,mul_comm p,mul_assoc,← mul_assoc p,eq,one_mul]]
  exact B.add_mem (B.add_mem (B.smul_mem x hw.1.1) (B.smul_mem y hw.1.2)) (B.smul_mem z hw.2.2)

omit [Fintype I] in
theorem coord_inj (pn : ∀ i, p i ≠ 0) : Function.Injective (LinearMap.mulLeft K p) := by
  intro u v e
  funext i
  exact mul_left_cancel₀ (pn i) (congrFun e i)

theorem both_into (prod : M*B ≤ coordinateOrthogonal N)
    (h0 : p ∈ M) (h1 : p*s ∈ M) (h2 : p*s*s ∈ M) :
    (both B s).map (LinearMap.mulLeft K p) ≤ coordinateOrthogonal (both N s) := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨b,hb,_,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
  intro u hu
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hu
  change (x+s*y) ⬝ᵥ (p*(b+s*c)) = 0
  have orth (m) (hm : m ∈ M) (v) (hv : v ∈ B) (n) (hn : n ∈ N) :
      n ⬝ᵥ (m*v) = 0 := prod (Submodule.mul_mem_mul hm hv) n hn
  have move (m v : I → K) : (s*y) ⬝ᵥ (m*v) = y ⬝ᵥ (m*s*v) := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    ring
  rw [mul_add,← mul_assoc,add_dotProduct,dotProduct_add,dotProduct_add,
    move p b,move (p*s) c,orth p h0 b hb x hx,orth _ h1 c hc x hx,
    orth _ h1 b hb y hy,orth _ h2 c hc y hy]
  simp

theorem seven (hr : Fintype.card I = 32) (n : finrank K N = 12) (b : finrank K B = 12)
    (prod : M*B ≤ coordinateOrthogonal N) (z : finrank K (conductor B M) = 6)
    (h0 : p ∈ M) (h1 : p*s ∈ M) (h2 : p*s*s ∈ M) (pn : ∀ i, p i ≠ 0)
    (span : ∀ m ∈ M, ∃ x y z : K, m = x • p + y • (p*s) + z • (p*s*s)) :
    7 ≤ finrank K (prior N s) := by
  have c := Submodule.finrank_mono (both_into M N B p s prod h0 h1 h2)
  rw [← (Submodule.equivMapOfInjective _ (coord_inj p pn) _).finrank_eq,
    finrank_coordinateOrthogonal,hr] at c
  have di := Submodule.finrank_mono (prior2_into M B p s pn span)
  rw [← (Submodule.equivMapOfInjective _ (coord_inj p⁻¹ (fun i => inv_ne_zero (pn i))) _).finrank_eq] at di
  have d := overlap B s
  have t := count B s
  have u := count N s
  omega

end Conic
end
end Rect33.Low
#print axioms Rect33.Low.Conic.seven
