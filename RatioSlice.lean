module

public import RatioCoefficients

@[expose] public section

/-! The rank-one condition modulo a moving space is read by a wedge.
On any transverse slice the first three coefficients suffice. -/

namespace DefectRatio
open Module
noncomputable section
variable {K W S E : Type*} [Field K]
  [AddCommGroup W] [Module K W] [AddCommGroup S] [Module K S]
  [AddCommGroup E] [Module K E]

def Linked (B : S →ₗ[K] E) (y z : E) : Prop :=
  ∃ c d : K, (c ≠ 0 ∨ d ≠ 0) ∧ c • y + d • z ∈ B.range

theorem Linked.test {B : S →ₗ[K] E} {y z : E} (h : Linked B y z)
    (P : E →ₗ[K] E) (kill : ∀ s, P (B s) = 0) (ℓ μ : Dual K E) :
    ℓ (P y) * μ (P z) = ℓ (P z) * μ (P y) := by
  obtain ⟨c,d,nz,s,e⟩ := h
  have zero (φ : Dual K E) : c * φ (P y) + d * φ (P z) = 0 := by
    have v := congrArg φ (kill s)
    simpa only [e,map_add,map_smul,smul_eq_mul,map_zero] using v
  rcases nz with hn|hn
  · apply mul_left_cancel₀ hn
    linear_combination μ (P z) * zero ℓ - ℓ (P z) * zero μ
  · apply mul_left_cancel₀ hn
    linear_combination ℓ (P y) * zero μ - μ (P y) * zero ℓ

theorem Linked.adjust {B : S →ₗ[K] E} {y z : E} (h : Linked B y z)
    (l : K) (s : S) : Linked B y (z - l • y - B s) := by
  obtain ⟨c,d,nz,e⟩ := h
  refine ⟨c+d*l,d,?_,?_⟩
  · by_cases hd : d = 0
    · rw [hd,zero_mul,add_zero]
      simpa [hd] using nz
    · exact Or.inr hd
  rw [show (c+d*l) • y + d • (z - l • y - B s) =
    (c • y+d • z)-d • B s by module]
  exact B.range.sub_mem e (B.range.smul_mem _ ⟨_,rfl⟩)

variable (A M : W →ₗ[K] E) (P : W →ₗ[K] E →ₗ[K] E) (a : W)

def slope : W →ₗ[K] E := (P a).comp A + P.flip (A a)

theorem slope_eq (v : W) : slope A P a v = P a (A v) + P v (A a) := rfl

theorem expand (v : W) (t : K) :
    P (a+t • v) (A (a+t • v)) =
      P a (A a)+ t • (slope A P a v + t • P v (A v)) := by
  simp only [slope_eq,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  module

variable {A M P a}

theorem jets [Infinite K] (v : W) (ma : M a = 0) (ℓ μ : Dual K E)
    (one : ℓ (P a (A a)) = 1) (zero : μ (P a (A a)) = 0)
    (vanish : Set.Finite {t : K |
      ℓ (P (a+t • v) (A (a+t • v))) * μ (P (a+t • v) (M (a+t • v))) ≠
      ℓ (P (a+t • v) (M (a+t • v))) * μ (P (a+t • v) (A (a+t • v)))}) :
    μ (P a (M v)) = 0 ∧
    μ (P v (M v)) = ℓ (P a (M v)) * μ (slope A P a v) ∧
    ℓ (slope A P a v) * μ (P v (M v)) =
      ℓ (P a (M v)) * μ (P v (A v)) + ℓ (P v (M v)) * μ (slope A P a v) := by
  have z : slope M P a v = P a (M v) := by rw [slope_eq,ma,map_zero,add_zero]
  apply wedge_coeff
  simp_rw [expand A P a v, expand M P a v] at vanish
  simpa only [z,ma,map_add,map_smul,map_zero,one,zero,zero_add,smul_eq_mul] using vanish


/-- On the slice, the natural map from the ordinary tensor product
into the quotient is injective. Only its consequences on simple
tensors are needed. -/
structure Slice (B : W →ₗ[K] S →ₗ[K] E) (a : W) where
  r : Dual K W
  ra : r a = 1
  H : E →ₗ[K] S
  read : ∀ w s, H (B w s) = r w • s
  pure : ∀ w, w ≠ 0 → Function.Injective (B w)
  disj : ∀ v w, w ∉ Submodule.span K {v} → ∀ x, B w x ∈ (B v).range → x = 0

namespace Slice
variable {B : W →ₗ[K] S →ₗ[K] E}
variable (G : Slice B a)

def test : W →ₗ[K] E →ₗ[K] E where
  toFun v := G.r v • LinearMap.id - (B v).comp G.H
  map_add' := by intro x y; rw [map_add,map_add,LinearMap.add_comp,add_smul];abel
  map_smul' := by intro t x; rw [map_smul,map_smul,LinearMap.smul_comp,smul_sub,smul_eq_mul,mul_smul]; rfl

theorem test_apply (v : W) (y : E) : G.test v y = G.r v • y - B v (G.H y) := rfl

theorem test_kill (v : W) (s : S) : G.test v (B v s) = 0 := by
  rw [test_apply,G.read,map_smul,sub_self]

theorem anchor (ha : A a ∉ (B a).range) : G.test a (A a) ≠ 0 := by
  rw [test_apply,G.ra,one_smul]
  exact fun h => ha ⟨_,(sub_eq_zero.mp h).symm⟩

theorem at_slice (v : W) (rv : G.r v = 0) (y : E) :
    G.test v y = - B v (G.H y) := by rw [test_apply,rv,zero_smul,zero_sub]

theorem at_zero (y : E) (h : G.test a y = 0) : y = B a (G.H y) := by
  rw [test_apply,G.ra,one_smul] at h
  exact sub_eq_zero.mp h

end Slice

theorem line_of_dual {x y : E} (all : ∀ μ : Dual K E, μ x = 0 → μ y = 0) :
    y ∈ Submodule.span K {x} := by
  by_contra h
  obtain ⟨μ,nz,mem⟩ := Submodule.exists_le_ker_of_notMem h
  exact nz (all μ (mem (Submodule.subset_span (Set.mem_singleton _))))

theorem norm_dual {x : E} (nz : x ≠ 0) : ∃ ℓ : Dual K E, ℓ x = 1 := by
  obtain ⟨μ,nonzero,_⟩ := Submodule.exists_le_ker_of_notMem
    (show x ∉ (⊥ : Submodule K E) from nz)
  exact ⟨(μ x)⁻¹ • μ, (show (μ x)⁻¹*μ x = 1 from inv_mul_cancel₀ nonzero)⟩

end
end DefectRatio
#print axioms DefectRatio.jets
