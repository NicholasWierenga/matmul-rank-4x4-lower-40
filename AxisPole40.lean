module

public import Pole40
public import AxisBinary40

@[expose] public section

/-! An isotropic simple symmetrizer produces a rank-two evaluation
    plane and an operator mapping the section onto that plane. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

open Length39.Four.Chart Length39.Three
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]

variable {T : H →ₗ[K] End K (V K)} {J : P3 K →ₗ[K] V K} {f : V K}
variable {X : P3 K →ₗ[K] Rect K} {r : P3 K}

theorem Triple.pole (A : Triple (pull T J) X)
    (dim : finrank K H = 3) (fn : f ≠ 0) (inj : Function.Injective J)
    (image : J.range = coordinateHyperplane f) (rn : r ≠ 0)
    (one : finrank K (X r).range = 1) (zero : X r r = 0) :
    ∃ y b : V K, ∃ α : Dual K H, ∃ l : V K, ∃ i : H, Pole T f y b l α i := by
  let R := pull T J
  obtain ⟨t,ht⟩ := DFunLike.ne_iff.mp
    (show X r ≠ 0 from fun h => rn (A.inj (h.trans (map_zero _).symm)))
  let b := X r t
  have bn : b ≠ 0 := ht
  have small : Submodule.span K {b} = (X r).range :=
    Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show b ∈ (X r).range from ⟨t,rfl⟩))
      (one.le.trans_eq (finrank_span_singleton bn).symm)
  have ax : Axis R r b := by
    refine ⟨rn,bn,?_,A.price r rn one⟩
    intro C hC
    obtain ⟨x,rfl⟩ := A.full.ge hC
    rw [A.sym,small]
    exact ⟨_,rfl⟩
  have dimG : 3 ≤ finrank K (symmSpace R) := by
    rw [← A.full,LinearMap.finrank_range_of_inj A.inj]
    simp [P3]
  obtain ⟨i,ni,sub⟩ := ax.plane dim dimG
  obtain ⟨w,wb⟩ := exists_dotProduct_eq_one _ bn
  let l₀ := (dotProductBilin K K w).comp (X r)
  obtain ⟨l,hl⟩ := (dotProductEquiv K (Fin 4)).surjective (l₀.comp J.leftInverse)
  have lm (x : P3 K) : l ⬝ᵥ J x = w ⬝ᵥ X r x := by
    change (dotProductEquiv K (Fin 4) l) (J x) = l₀ x
    rw [hl,LinearMap.comp_apply,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
  have form (x : P3 K) : X r x = (l ⬝ᵥ J x) • b := by
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp (small.ge (show X r x ∈ (X r).range from ⟨x,rfl⟩))
    rw [lm,← e,dotProduct_smul,wb,smul_eq_mul,mul_one]
  let α := (dotProductBilin K K b).comp (R.flip t)
  have eq (h : H) (x : P3 K) : b ⬝ᵥ R h x = α h * (l ⬝ᵥ J x) := by
    change X r t ⬝ᵥ R h x = (b ⬝ᵥ R h t) * (l ⬝ᵥ J x)
    rw [A.law r h t x,form x,smul_dotProduct,smul_eq_mul,mul_comm]
  have an : α ≠ 0 := by
    obtain ⟨h,x,nz⟩ := A.all b bn
    exact fun e => nz ((eq h x).trans (by rw [e,LinearMap.zero_apply,zero_mul]))
  have read (h : H) : X t t ⬝ᵥ R h r = α h := by
    rw [A.law t h t r,A.sym t r]
    rfl
  have mem (x : P3 K) : f ⬝ᵥ J x = 0 := image.le ⟨x,rfl⟩
  refine ⟨J r,b,α,l,i,fn,fun e => rn (inj (e.trans (map_zero _).symm)),mem r,bn,
    by rw [lm,zero,dotProduct_zero],an,⟨J t,mem t,?_⟩,?_,ni,ax.price,?_,⟨X t t,read⟩,?_⟩
  · rw [lm]
    exact one_ne_zero ∘ wb.symm.trans
  · intro h v hv
    obtain ⟨x,rfl⟩ := image.ge hv
    exact eq h x
  · intro v hv
    obtain ⟨x,rfl⟩ := image.ge hv
    exact sub x
  intro v hv hl h e
  obtain ⟨x,rfl⟩ := image.ge hv
  obtain ⟨g,hg⟩ := sub t
  change R h r = R i x at e
  change R g r = R i t at hg
  rw [← read,e,A.law t i t x,← hg,A.sym t x,A.law x g t r,A.sym x r,
    form x,hl,zero_smul,zero_dotProduct]

end
end Length39.Four.Relations
