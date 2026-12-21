module

public import PhysicalDiff40

@[expose] public section

/-! An operator can have rank at most one on a generic hyperplane only if it has rank at most one on the full space. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)}

open Length39.Three
variable {i : H} {f : V K}

omit [FiniteDimensional K H] in
theorem factor (F : End K (V K)) (f : V K) (all : ∀ v ∈ F.ker, f ⬝ᵥ v = 0) :
    ∃ l : Dual K (V K), ∀ v, l (F v) = f ⬝ᵥ v := by
  obtain ⟨R,hR⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let L := R.comp F.range.subtype.leftInverse
  have right (x : V K) : F (L (F x)) = F x := by
    have eq : L (F x) = R (F.rangeRestrict x) := by
      change R (F.range.subtype.leftInverse (F.range.subtype (F.rangeRestrict x))) = _
      rw [LinearMap.leftInverse_apply_of_inj F.range.ker_subtype]
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun hR (F.rangeRestrict x))
  refine ⟨(dotProductBilin K K f).comp L,?_⟩
  intro v
  have e := all (L (F v)-v) (LinearMap.mem_ker.mpr (by rw [map_sub,right,sub_self]))
  rw [dotProduct_sub] at e
  exact sub_eq_zero.mp e

namespace Physical
variable [CharZero K] [IsAlgClosed K] (P : Physical T)
include P

theorem generic_kernel (free : FreeOver (coefficients T) f)
    (ni : i ≠ 0) (small : finrank K (T i).range ≤ 2) :
    ∃ v ∈ (T i).ker, f ⬝ᵥ v ≠ 0 := by
  by_contra! zero
  obtain ⟨l,hl⟩ := factor (T i) f zero
  let A := flat T i
  let U := (T i).ker
  have low : 2 ≤ finrank K U := by
    have d := (T i).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at d
    unfold U
    omega
  let X : H →ₗ[K] Dual K U :=
    { toFun h := (l.comp (T h)).domRestrict U
      map_add' := by
        intro h j
        apply LinearMap.ext
        intro v
        change l (T (h+j) v.val) = l (T h v.val) + l (T j v.val)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro a h
        apply LinearMap.ext
        intro v
        change l (T (a • h) v.val) = a • l (T h v.val)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  have onto : A.map X = ⊤ := by
    apply top_unique
    intro l' _
    obtain ⟨φ,hφ⟩ := l'.exists_extend
    obtain ⟨q,rfl⟩ := (dotProductEquiv K (Fin 4)).surjective φ
    obtain ⟨δ,hd,eq⟩ := free q
    obtain ⟨h,hh,tan⟩ := moving_flat i hd
    refine ⟨h,hh,?_⟩
    apply LinearMap.ext
    intro v
    have d := congrArg δ (zero _ v.property)
    rw [diff_dot,map_zero,show δ ∘ f = q from funext eq] at d
    change l (T h v.val) = l' v
    rw [eq_neg_of_add_eq_zero_left (tan v),map_neg,hl,← eq_neg_of_add_eq_zero_left d]
    exact DFunLike.congr_fun hφ v
  have big : 2 ≤ finrank K (A.map X) := by
    rw [onto,finrank_top,Subspace.dual_finrank_eq]
    exact low
  have hit : i ∈ A ⊓ X.ker := by
    refine ⟨in_flat.mpr (fun v => ⟨v.val,rfl⟩),LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    intro v
    change l (T i v.val) = 0
    rw [LinearMap.mem_ker.mp v.property,map_zero]
  have one := Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨_,hit,ni⟩)
  have top : A = ⊤ := by
    have hi := (Nat.add_le_add big one).trans_eq (count_kernel X A)
    exact Submodule.eq_top_of_finrank_eq (le_antisymm A.finrank_le (P.dim.le.trans hi))
  exact P.no_compression i ni small
    (fun j v hv => in_flat.mp (show j ∈ A from top.ge trivial) ⟨v,hv⟩)

theorem preserve_two (free : FreeOver (coefficients T) f)
    (rank : 2 ≤ finrank K (T i).range) : 2 ≤ finrank K (restrict f (T i)).range := by
  by_contra! low
  have inclusion : (restrict f (T i)).ker.map (coordinateHyperplane f).subtype ≤ (T i).ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have size := Submodule.finrank_mono inclusion
  rw [Submodule.finrank_map_subtype_eq] at size
  have dim := (restrict f (T i)).finrank_range_add_finrank_ker
  have cost := (T i).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at cost
  have fn : f ≠ 0 := by
    intro e
    obtain ⟨δ,_,h⟩ := free (1 : V K)
    have he := h 0
    rw [e,Pi.zero_apply,Pi.one_apply,map_zero] at he
    exact zero_ne_one he
  have count := hyper_dim f fn
  have n : i ≠ 0 := by
    intro e
    rw [e,map_zero,LinearMap.range_zero,finrank_bot] at rank
    contradiction
  have big : 2 ≤ finrank K (T i).ker := (show ∀ a b c d : ℕ,
      a < 2 → a+b=c → c+1=4 → b≤d → 2≤d by omega) _ _ _ _ low dim count size
  have eq := Submodule.eq_of_le_of_finrank_le inclusion (by
    rw [Submodule.finrank_map_subtype_eq]
    exact (show ∀ a b c r k : ℕ, a < 2 → a+b=c → c+1=4 → 2 ≤ r → r+k=4 → k≤b by omega)
      _ _ _ _ _ low dim count rank cost)
  obtain ⟨v,hv,nz⟩ := P.generic_kernel free n
    ((show ∀ r k : ℕ, r+k=4 → 2≤k → r≤2 by omega) _ _ cost big)
  obtain ⟨w,_,rfl⟩ := eq.ge hv
  exact nz w.property

end Physical

end
end Length39.Four.Relations
