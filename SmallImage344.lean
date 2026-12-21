module

public import HighBounds344

@[expose] public section

/-! A space extending the diagonal maps by at most one dimension
imposes a common kernel on all symmetric families. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]


abbrev diagonalSpace (K : Type*) [Field K] := (diagonal K).range

theorem diagonal_rank {T : Double K} (mem : T ∈ diagonalSpace K) (tn : T ≠ 0) :
    finrank K T.range = 3 := by
  obtain ⟨s,rfl⟩ := mem
  have sn : s ≠ 0 := fun e => tn (by rw [e,map_zero])
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one s sn
  have inj : Function.Injective (diagonal K s) := by
    intro u v he
    have eq : (s ⬝ᵥ x) • u = (s ⬝ᵥ x) • v := DFunLike.congr_fun he x
    rwa [dotProduct_comm,hx,one_smul,one_smul] at eq
  rw [LinearMap.finrank_range_of_inj inj]
  simp [Three]

theorem diag_size : finrank K (diagonalSpace K) = 4 := by
  rw [diagonalSpace,LinearMap.finrank_range_of_inj diagonal_inj]
  simp [V]

variable {U : Submodule K (Double K)}
    (sub : diagonalSpace K ≤ U) (size : finrank K U ≤ 5)
include sub size

theorem diag_hyper (T : Double K) (ht : T ∈ U) (out : T ∉ diagonalSpace K)
    (R : Double K) (hr : R ∈ U) : ∃ c : K, R - c • T ∈ diagonalSpace K := by
  by_contra! non
  let F : V K × (K × K) →ₗ[K] Double K :=
    (diagonal K).coprod (((LinearMap.id : K →ₗ[K] K).smulRight T).coprod
      ((LinearMap.id : K →ₗ[K] K).smulRight R))
  have null : ∀ y, F y = 0 → y = 0 := by
    rintro ⟨v,c,d⟩ h
    change diagonal K v + (c • T + d • R) = 0 at h
    have mem : c • T + d • R ∈ diagonalSpace K := by
      exact ⟨-v,(map_neg _ _).trans (neg_eq_of_add_eq_zero_right h)⟩
    have dz : d = 0 := by
      by_contra dn
      apply non (-(d⁻¹*c))
      have e : R - (-(d⁻¹*c)) • T = d⁻¹ • (c • T + d • R) := by
        apply LinearMap.ext
        intro v
        apply LinearMap.ext
        intro x
        funext i
        simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
          Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        field_simp
        ring
      rw [e]
      exact (diagonalSpace K).smul_mem _ mem
    rw [dz,zero_smul,add_zero] at mem
    have cz : c = 0 := by
      by_contra cn
      exact out (((diagonalSpace K).smul_mem_iff cn).mp mem)
    rw [cz,dz,zero_smul,zero_smul,add_zero,add_zero] at h
    have vz : v = 0 := diagonal_inj (h.trans (map_zero _).symm)
    rw [vz,cz,dz]
    rfl
  have inj : Function.Injective F := by
    intro x y e
    apply sub_eq_zero.mp
    apply null
    have hz : F (x-y) + F y = 0 + F y := by
      rw [← map_add,sub_add_cancel,e,zero_add]
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    funext i
    exact add_right_cancel (congrArg (fun A : Double K => A v w i) hz :
      (F (x-y)) v w i + (F y) v w i = (0 : Double K) v w i + (F y) v w i)
  have le : F.range ≤ U := by
    rintro _ ⟨⟨v,c,d⟩,rfl⟩
    exact U.add_mem (sub (show diagonal K v ∈ diagonalSpace K from ⟨_,rfl⟩))
      (U.add_mem (U.smul_mem c ht) (U.smul_mem d hr))
  have count := (Submodule.finrank_mono le).trans size
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,Module.finrank_prod,finrank_self,
    show finrank K (V K) = 4 by simp [V]] at count
  omega

theorem pre_two (F : Three K →ₗ[K] Double K) (into : F.range ≤ U) :
    2 ≤ finrank K ((diagonalSpace K).comap F) := by
  by_cases equal : U ≤ diagonalSpace K
  · have eq : (diagonalSpace K).comap F = ⊤ :=
      top_unique (fun v _ => equal (into ⟨v,rfl⟩))
    rw [eq,finrank_top]
    simp [Three]
  obtain ⟨T,ht,out⟩ := Set.not_subset.mp equal
  obtain ⟨g,gn,hg⟩ := Submodule.exists_le_ker_of_notMem (K:=K) (V:=Double K)
    (p:=diagonalSpace K) (v:=T) out
  have incl : (g.comp F).ker ≤ (diagonalSpace K).comap F := by
    intro v hv
    obtain ⟨c,hc⟩ := diag_hyper sub size T ht out (F v) (into ⟨v,rfl⟩)
    have z := congrArg g (show F v - c • T + c • T = F v by abel)
    rw [map_add,LinearMap.mem_ker.mp (hg hc),zero_add,map_smul,smul_eq_mul,
      show g (F v) = 0 from hv] at z
    rw [(mul_eq_zero.mp z).resolve_right gn,zero_smul,show F v - 0 = F v by ext;simp] at hc
    exact hc
  apply le_trans _ (Submodule.finrank_mono incl)
  have hi := (g.comp F).range.finrank_le
  have d := (g.comp F).finrank_range_add_finrank_ker
  rw [show finrank K (Three K) = 3 by simp [Three]] at d
  rw [finrank_self] at hi
  omega

theorem one_read (T R : Double K) (ht : T ∈ U) (hr : R ∈ U)
    (low : finrank K T.range ≤ 1) (small : finrank K R.range ≤ 1) (tn : T ≠ 0) :
    R ∈ Submodule.span K {T} := by
  have out : T ∉ diagonalSpace K := by
    intro mem
    rw [diagonal_rank mem tn] at low
    omega
  obtain ⟨c,mem⟩ := diag_hyper sub size T ht out R hr
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c,(sub_eq_zero.mp ?_).symm⟩
  by_contra ne
  have le : (R - c • T).range ≤ T.range ⊔ R.range := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.sub_apply,LinearMap.smul_apply]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨x,rfl⟩)
      (Submodule.mem_sup_left (T.range.smul_mem _ ⟨x,rfl⟩))
  have d := Submodule.finrank_sup_add_finrank_inf_eq T.range R.range
  have h := Submodule.finrank_mono le
  rw [diagonal_rank mem ne] at h
  omega

abbrev Family (K : Type*) [Field K] := Three K →ₗ[K] Double K

theorem symmetric_rank (F : Family K) (into : F.range ≤ U)
    (sym : ∀ u v, F u v = F v u) (u : Three K) :
    finrank K (F u).range ≤ 1 := by
  let H := (diagonalSpace K).comap F
  have dim : 2 ≤ finrank K H :=
    pre_two sub size F into
  have kill (v) (hv : v ∈ H) : F v = 0 := by
    by_contra non
    obtain ⟨s,hs⟩ := (show F v ∈ diagonalSpace K from hv)
    have sn : s ≠ 0 := fun h => non (by rw [← hs,h,map_zero])
    obtain ⟨x,hx⟩ := exists_dotProduct_eq_one s sn
    have line : H ≤ Submodule.span K {v} := by
      intro w hw
      obtain ⟨t,ht⟩ := (show F w ∈ diagonalSpace K from hw)
      have val := DFunLike.congr_fun (sym w v) x
      rw [← hs,← ht] at val
      change (t ⬝ᵥ x) • v = (s ⬝ᵥ x) • w at val
      rw [dotProduct_comm s x,hx,one_smul] at val
      exact Submodule.mem_span_singleton.mpr ⟨_,val⟩
    have vn : v ≠ 0 := fun e => non (by rw [e,map_zero])
    have lo := Submodule.finrank_mono line
    rw [finrank_span_singleton vn] at lo
    omega
  have le : H ≤ (F u).ker := by
    intro v hv
    rw [LinearMap.mem_ker,sym,kill v hv,LinearMap.zero_apply]
  have lo := dim.trans (Submodule.finrank_mono le)
  have d := (F u).finrank_range_add_finrank_ker
  rw [show finrank K (Three K) = 3 by simp [Three]] at d
  omega

end
end Rect33.Two

#print axioms Rect33.Two.one_read
#print axioms Rect33.Two.symmetric_rank





