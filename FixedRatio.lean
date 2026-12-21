module

public import RatioSlice

@[expose] public section

/-! On a transverse slice, a zero at one point extends to a linear
kernel of dimension at least two. -/

namespace DefectRatio
open Module
noncomputable section
variable {K W S E : Type*} [Field K]
  [AddCommGroup W] [Module K W] [AddCommGroup S] [Module K S]
  [AddCommGroup E] [Module K E]

variable {A M : W →ₗ[K] E} {a : W} {B : W →ₗ[K] S →ₗ[K] E}

theorem zero_tangent {x y : E} (ℓ : Dual K E) (one : ℓ x = 1) (z : ℓ y = 0)
    (all : ∀ μ : Dual K E, μ x = 0 → μ y = 0) : y = 0 := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (line_of_dual all)
  rw [map_smul,one,smul_eq_mul,mul_one] at z
  rw [z,zero_smul]

theorem scaled_tangent {x y : E} (ℓ : Dual K E) (one : ℓ x = 1)
    (all : ∀ μ : Dual K E, μ x = 0 → μ y = 0) : y = ℓ y • x := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (line_of_dual all)
  rw [map_smul,one,smul_eq_mul,mul_one]

variable [Infinite K]

namespace Slice
variable (G : Slice B a)

theorem kill_direction
    (ma : M a = 0) (ℓ : Dual K E) (one : ℓ (G.test a (A a)) = 1)
    (gen : ∀ v, Set.Finite {t : K | ¬ Linked (B (a+t • v)) (A (a+t • v)) (M (a+t • v))})
    (v : W) (vn : v ≠ 0) (rv : G.r v = 0) (lv : ℓ (G.test a (M v)) = 0)
    (w : W) (rw0 : G.r w = 0) (out : w ∉ Submodule.span K {v}) : M v = 0 := by
  have coeff := fun (u : W) (μ : Dual K E) (z : μ (G.test a (A a)) = 0) =>
    jets u ma ℓ μ one z (by
      apply (gen u).subset
      intro t ht h
      exact ht (h.test _ (G.test_kill _) _ _))
  have m0 := zero_tangent ℓ one lv (fun μ z => (coeff v μ z).1)
  have second := scaled_tangent (y:=G.test v (M v)) ℓ one (fun μ z => by
    rw [(coeff v μ z).2.1,lv,zero_mul])
  by_contra mv
  have nz : G.H (M v) ≠ 0 := fun h =>
    mv ((G.at_zero _ m0).trans (by rw [h,map_zero]))
  have cn : ℓ (G.test v (M v)) ≠ 0 := by
    intro h
    rw [h,zero_smul,G.at_slice v rv,neg_eq_zero] at second
    exact nz (G.pure v vn (second.trans (map_zero _).symm))
  have outside : B w (G.H (M v)) ∉ (B v).range := fun h => nz (G.disj v w out _ h)
  obtain ⟨μ,nonzero,inc⟩ := Submodule.exists_le_ker_of_notMem outside
  have kill (x : S) : μ (B v x) = 0 := inc (show B v x ∈ (B v).range from ⟨_,rfl⟩)
  have z : μ (G.test a (A a)) = 0 := by
    have e : μ (G.test v (M v)) = 0 := by rw [G.at_slice _ rv,map_neg,kill,neg_zero]
    rw [second,map_smul,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left cn
  have low : μ (slope A G.test a v) = 0 := by
    have h := (coeff v μ z).2.2
    rw [(coeff v μ z).2.1,lv,zero_mul,mul_zero,zero_mul,zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left cn
  have eq := (coeff (v+w) μ z).2.1
  rw [map_add M, map_add (G.test a), map_add ℓ, lv,zero_add,
    map_add (slope A G.test a),map_add μ,low,zero_add,← (coeff w μ z).2.1] at eq
  rw [G.at_slice (v+w) (by rw [map_add,rv,rw0,add_zero]),G.at_slice w rw0,
    map_add B, LinearMap.add_apply, map_neg, map_neg, map_add μ,kill,zero_add,
    map_add G.H,map_add (B w),map_add μ,neg_inj,add_eq_right] at eq
  exact nonzero eq

include G in
theorem extra_kernel [FiniteDimensional K W] (dim : finrank K W = 3)
    (ma : M a = 0) (an : A a ∉ (B a).range)
    (gen : ∀ v, Set.Finite {t : K | ¬ Linked (B (a+t • v)) (A (a+t • v)) (M (a+t • v))}) :
    ∃ v, M v = 0 ∧ v ∉ Submodule.span K {a} := by
  obtain ⟨ℓ,one⟩ := norm_dual (K:=K) (G.anchor an)
  let f : Dual K W := ℓ.comp ((G.test a).comp M)
  let L := G.r.prod f
  have bad : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by rw [Module.finrank_prod,finrank_self,dim];decide)
  obtain ⟨v,hv,vn⟩ := L.ker.ne_bot_iff.mp bad
  have rv : G.r v = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hv)
  have lv : ℓ (G.test a (M v)) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hv)
  have more : ¬G.r.ker ≤ Submodule.span K {v} := by
    intro le
    have h := Submodule.finrank_mono le
    rw [finrank_span_singleton vn] at h
    have r := G.r.range.finrank_le
    rw [finrank_self] at r
    have k := G.r.finrank_range_add_finrank_ker
    omega
  obtain ⟨w,hw,out⟩ := Set.not_subset.mp more
  refine ⟨v,G.kill_direction ma ℓ one gen v vn rv lv w hw out,?_⟩
  intro h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  rw [map_smul,G.ra,smul_eq_mul,mul_one] at rv
  exact vn (by rw [rv,zero_smul])

end Slice
end
end DefectRatio
#print axioms DefectRatio.Slice.extra_kernel
