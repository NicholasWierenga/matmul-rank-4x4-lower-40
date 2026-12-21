module

public import PlanePair40

@[expose] public section

/-! If pointwise spans have dimension at most two and the total span
has dimension at least four, rank-two generators can use at most two
different kernel directions. -/
namespace Length39.Small.Plane
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I X Y : Type*} [Field K] [Fintype I]
variable [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

def pair (D E : X →ₗ[K] Y) : X →ₗ[K] (K × K) →ₗ[K] Y where
  toFun x := (LinearMap.fst K K K).smulRight (D x) + (LinearMap.snd K K K).smulRight (E x)
  map_add' := by
    intros
    apply LinearMap.ext
    intro c
    simp only [LinearMap.add_apply,LinearMap.smulRight_apply,map_add,smul_add]
    abel
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro c
    simp only [LinearMap.add_apply,LinearMap.smulRight_apply,map_smul,LinearMap.smul_apply,
      RingHom.id_apply,smul_add]
    rw [smul_comm _ a,smul_comm _ a]

theorem pair_val (D E : X →ₗ[K] Y) (x : X) (p : K × K) :
    pair D E x p = p.1 • D x + p.2 • E x := rfl

theorem pair_inj {D E : X →ₗ[K] Y} {x : X} (dx : D x ≠ 0)
    (ex : E x ∉ Submodule.span K {D x}) : Function.Injective (pair D E x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  rw [pair_val] at hp
  have zero : p.2 = 0 := by
    by_contra hn
    apply ex
    apply (Submodule.smul_mem_iff _ hn).mp
    rw [eq_neg_of_add_eq_zero_right hp]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  rw [zero,zero_smul,add_zero] at hp
  exact Prod.ext ((smul_eq_zero.mp hp).resolve_right dx) zero

theorem inj_open {Z : Type*} [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (T : X →ₗ[K] Z →ₗ[K] Y) : OpenLine K {x | Function.Injective (T x)} := by
  convert kernel_open T 0 using 1
  ext x
  simp [LinearMap.ker_eq_bot,Submodule.finrank_eq_zero]

def values (A : I → X →ₗ[K] Y) : X →ₗ[K] (I → K) →ₗ[K] Y :=
  (Fintype.linearCombination K A).flip

theorem value_single [DecidableEq I] (A : I → X →ₗ[K] Y) (x : X) (i : I) :
    values A x (Pi.single i 1) = A i x := by
  simp [values,LinearMap.flip_apply,Fintype.linearCombination_apply,
    Pi.single_apply,ite_smul,zero_smul]

theorem value_range (A : I → X →ₗ[K] Y) (x : X) :
    (values A x).range = Submodule.span K (Set.range fun i => A i x) := by
  rw [← Fintype.range_linearCombination]
  congr 1
  apply LinearMap.ext
  intro c
  simp [values,Fintype.linearCombination_apply,LinearMap.sum_apply]

variable [FiniteDimensional K Y]
structure Narrow (A : I → X →ₗ[K] Y) : Prop where
  thin : ∀ x, finrank K (values A x).range ≤ 2
  rank : ∀ i, finrank K (A i).range ≤ 2
  large : 4 ≤ finrank K (⨆ i, (A i).range : Submodule K Y)

namespace Narrow
variable {A : I → X →ₗ[K] Y} (G : Narrow A) {i j k : I} {x : X}

omit [FiniteDimensional K Y] in
theorem pair_range : (pair (A i) (A j) x).range ≤ (values A x).range := by
  rw [value_range]
  rintro _ ⟨p,rfl⟩
  rw [pair_val]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))

include G
omit [FiniteDimensional K Y] in
theorem full (inj : Function.Injective (pair (A i) (A j) x)) :
    (values A x).range = (pair (A i) (A j) x).range := by
  symm
  apply Submodule.eq_of_le_of_finrank_le pair_range
  rw [LinearMap.finrank_range_of_inj inj,finrank_prod,finrank_self]
  exact G.thin x

variable [Infinite K]

theorem independent (inj : Function.Injective (pair (A i) (A j) x)) :
    4 ≤ finrank K ↥((A i).range ⊔ (A j).range : Submodule K Y) := by
  let H := (A i).range ⊔ (A j).range
  have mem (z : X) (hz : Function.Injective (pair (A i) (A j) z)) (k : I) : A k z ∈ H := by
    have hit : A k z ∈ (values A z).range := by
      rw [value_range]
      exact Submodule.subset_span ⟨k,rfl⟩
    rw [G.full hz] at hit
    obtain ⟨p,hp⟩ := hit
    rw [← hp,pair_val]
    exact H.add_mem (H.smul_mem _ (Submodule.mem_sup_left ⟨_,rfl⟩))
      (H.smul_mem _ (Submodule.mem_sup_right ⟨_,rfl⟩))
  refine G.large.trans (Submodule.finrank_mono (iSup_le ?_))
  rintro k _ ⟨y,rfl⟩
  obtain ⟨t,tn,ht⟩ := (inj_open (pair (A i) (A j))).line x inj y
  apply (Submodule.smul_mem_iff _ tn).mp
  have mt := mem _ ht k
  rw [map_add,map_smul] at mt
  exact (H.add_mem_iff_right (mem _ inj k)).mp mt

theorem follows (low : finrank K ↥((A i).range ⊔ (A j).range : Submodule K Y) < 4)
    (ix : A i x ≠ 0) : A j x ∈ Submodule.span K {A i x} := by
  by_contra bad
  exact (not_lt_of_ge (G.independent (pair_inj ix bad))) low

theorem exact_two (hn : A i ≠ 0) : finrank K (A i).range = 2 := by
  by_contra ne
  have ne' := G.rank i
  have small : finrank K (A i).range ≤ 1 := by omega
  have ex : ∃ x, A i x ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext h)
  obtain ⟨y,hy⟩ := ex
  have land : (⨆ j, (A j).range) ≤ (A i).range := by
    apply iSup_le
    intro j
    have comb := Submodule.finrank_sup_add_finrank_inf_eq (A i).range (A j).range
    have rj := G.rank j
    have low : finrank K ↥((A i).range ⊔ (A j).range : Submodule K Y) < 4 := by omega
    have inr (z : X) (hz : A i z ≠ 0) : A j z ∈ (A i).range :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (show A i z ∈ (A i).range from ⟨z,rfl⟩)
        (G.follows low hz)
    rintro _ ⟨x,rfl⟩
    by_cases h : A i x = 0
    · have h' := inr (y+x) (by rw [map_add,h,add_zero];exact hy)
      rw [map_add] at h'
      exact ((A i).range.add_mem_iff_right (inr y hy)).mp h'
    exact inr _ h
  have bad := G.large.trans (Submodule.finrank_mono land)
  omega

theorem four (hn : A i ≠ 0) (hx : A i x = 0) (nz : A j x ≠ 0) :
    4 ≤ finrank K ↥((A i).range ⊔ (A j).range : Submodule K Y) := by
  by_contra! low
  have bad : (A i).range ≤ Submodule.span K {A j x} := by
    rintro _ ⟨y,rfl⟩
    by_cases hy : A i y = 0
    · rw [hy];exact Submodule.zero_mem _
    have both := G.follows low (x:=y+x) (by rw [map_add,hx,add_zero];exact hy)
    rw [map_add,map_add,hx,add_zero] at both
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.add_mem_iff_right _ (G.follows low hy)).mp both)
    have cn : c ≠ 0 := fun h => nz (hc.symm.trans (by rw [h,zero_smul]))
    apply (Submodule.smul_mem_iff _ cn).mp
    rw [hc]
    exact Submodule.mem_span_singleton_self _
  have le := Submodule.finrank_mono bad
  rw [G.exact_two hn,finrank_span_singleton nz] at le
  contradiction

theorem separate (hn : A i ≠ 0) (hx : A i x = 0) (nz : A j x ≠ 0)
    {y : Y} (hy : y ∈ (A i).range) (hy' : y ∈ (A j).range) : y = 0 := by
  have high := G.four hn hx nz
  have le := Submodule.finrank_sup_add_finrank_inf_eq (A i).range (A j).range
  have ri := G.rank i
  have rj := G.rank j
  have bot : (A i).range ⊓ (A j).range = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact (Submodule.mem_bot _).mp (bot.le ⟨hy,hy'⟩)

theorem no_three (hn : A k ≠ 0) (hx : A k x = 0) (ix : A i x ≠ 0) (jx : A j x ≠ 0)
    {y : X} (iy : A i y = 0) (jy : A j y ≠ 0) : False := by
  classical
  have ni : A i ≠ 0 := fun z => ix (by rw [z];rfl)
  have out : A j x ∉ Submodule.span K {A i x} := by
    intro h
    apply jx
    apply G.separate ni iy jy _ ⟨x,rfl⟩
    exact ((Submodule.span_singleton_le_iff_mem (A i x) (A i).range).mpr ⟨x,rfl⟩) h
  have inj := pair_inj ix out
  have size : finrank K (values A x).range = 2 := by
    rw [G.full inj,LinearMap.finrank_range_of_inj inj,finrank_prod,finrank_self]
  have land : (A k).range ≤ (values A x).range := by
    rintro _ ⟨z,rfl⟩
    rw [← value_single A z k]
    apply tangent (values A x) (values A z)
    · intro c
      rw [← map_smul,← map_sub,size]
      exact G.thin _
    rw [value_single,hx]
  have eq := Submodule.eq_of_le_of_finrank_le land (by rw [size,G.exact_two hn])
  apply ix
  refine G.separate hn hx ix ?_ ⟨x,rfl⟩
  rw [eq]
  exact ⟨Pi.single i 1,value_single _ _ _⟩

end Narrow
end
end Length39.Small.Plane

#print axioms Length39.Small.Plane.Narrow.no_three

