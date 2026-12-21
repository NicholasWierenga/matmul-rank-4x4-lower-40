module

public import NoCompression40

@[expose] public section

/-! No generic hyperplane admits an invertible reciprocal identification with three physical maps. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)}

def inverseSpace (T : H →ₗ[K] End K (V K)) : Submodule K (H →ₗ[K] V K) where
  carrier := {F | ∀ i j, T i (F j) = T j (F i)}
  zero_mem' := by
    intro i j
    rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero,map_zero]
  add_mem' := by
    intro F G hf hg i j
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,hf i j,hg i j]
  smul_mem' := by
    intro c F hf i j
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,hf i j]

namespace Physical
variable [CharZero K] [IsAlgClosed K] (P : Physical T)
include P

theorem inverse_size : finrank K (inverseSpace T) ≤ 3 := by
  by_contra! many
  obtain ⟨e,hi⟩ := P.wide
  have en : e ≠ 0 := by
    intro h
    rw [h,map_zero,LinearMap.range_zero,finrank_bot] at hi
    contradiction
  have small : finrank K (T e).ker ≤ 1 := by
    have d := (T e).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at d
    omega
  let D := inverseSpace T
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) _
  let E := (LinearMap.applyₗ (M₂:=V K) e).domRestrict D
  have inj : Function.Injective E := by
    apply (injective_iff_map_eq_zero _).mpr
    intro F hz
    have into : F.val.range ≤ (T e).ker := by
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [F.property e i,show F.val e = 0 from hz,map_zero]
    apply Subtype.ext
    apply LinearMap.ext
    intro i
    by_contra bad
    have sub : (T.flip (F.val i)).range ≤ F.val.range.map (T i) := by
      rintro _ ⟨j,rfl⟩
      exact ⟨_,⟨j,rfl⟩,F.property i j⟩
    exact (by decide : ¬(2:ℕ) ≤ 1) ((P.high _ bad).trans ((Submodule.finrank_mono sub).trans
      ((Submodule.finrank_map_le _ _).trans ((Submodule.finrank_mono into).trans small))))
  have onto : Function.Surjective E := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]]
    exact le_antisymm ((LinearMap.finrank_le_finrank_of_injective inj).trans_eq (by simp [V])) many
  let J := D.subtype.comp (LinearEquiv.ofBijective E ⟨inj,onto⟩).symm.toLinearMap
  have he (v : V K) : J v e = v := (LinearEquiv.ofBijective E ⟨inj,onto⟩).apply_symm_apply v
  have cross (i j : H) (v : V K) : T i (J v j) = T j (J v i) :=
    ((LinearEquiv.ofBijective E ⟨inj,onto⟩).symm v).property i j
  have id (i : H) (v : V K) : T e (J v i) = T i v := by rw [cross,he]
  have unit : J.flip e = 1 := LinearMap.ext he
  have test (z : V K) (mem : z ∈ (T e).ker) (zn : z ≠ 0) : Function.Injective (J.flip.flip z) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro i hz
    have m : i ∈ (T.flip z).ker := by
      change T i z = 0
      rw [← id,show J z i = 0 from hz,map_zero]
    rw [P.kernel en zn mem] at m
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp m
    change J z (c • e) = 0 at hz
    rw [map_smul,he] at hz
    rw [(smul_eq_zero.mp hz).resolve_right zn,zero_smul]
  have line (i j : H) (w : V K) : bracket (J.flip i) (J.flip j) w ∈ (T e).ker := by
    change T e (J (J w j) i - J (J w i) j) = 0
    rw [map_sub,id,id,cross,sub_self]
  obtain ⟨x,xn,eig⟩ := almost unit P.dim _ small test line
  have le : (T.flip x).range ≤ Submodule.span K {T e x} := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,hc⟩ := eig i
    change J x i = c • x at hc
    exact Submodule.mem_span_singleton.mpr ⟨c,by rw [← map_smul,← hc,id];rfl⟩
  have lo := (P.high x xn).trans (Submodule.finrank_mono le)
  exact (by decide : ¬(2:ℕ) ≤ 1) (lo.trans (finrank_span_le_card ({T e x} : Set (V K))))

end Physical

end
end Length39.Four.Relations
