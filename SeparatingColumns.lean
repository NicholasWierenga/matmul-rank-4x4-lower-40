module

public import Corrections

@[expose] public section

/-! Choose two corrected columns which, together with the anchor
column and the distinguished column, still form a basis. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}

def Separating (η y b c : V K) : Prop := ∀ B : M4 K,
  B *ᵥ η = 0 → B *ᵥ y = 0 → B *ᵥ b = 0 → B *ᵥ c = 0 → B = 0

omit [Fintype I] in
theorem outside_small (L : Submodule K (V K)) (small : finrank K L ≤ 3) :
    ∃ x, x ∉ L := by
  by_contra! h
  have e : L = ⊤ := top_unique (fun x _ => h x)
  rw [e,finrank_top,show finrank K (V K) = 4 by simp [V]] at small
  contradiction

omit [Fintype I] in
theorem choose_columns {y : V K} (hn : η ≠ 0) (out : y ∉ Submodule.span K {η}) :
    ∃ b c, ∀ α β : K, Separating η y (b - α • y) (c - β • y) := by
  let P := Submodule.span K {η} ⊔ Submodule.span K {y}
  have dp : finrank K P = 2 := by
    unfold P
    rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton hn]
  obtain ⟨b,bp⟩ := outside_small P (by omega)
  let R := P ⊔ Submodule.span K {b}
  have dr : finrank K R = 3 := by
    unfold R
    rw [Submodule.finrank_sup_span_singleton bp,dp]
  obtain ⟨c,cr⟩ := outside_small R dr.le
  have top : R ⊔ Submodule.span K {c} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton cr,dr]
    simp [V]
  refine ⟨b,c,?_⟩
  intro α β B he hy hb hc
  rw [mulVec_sub,mulVec_smul,hy,smul_zero,sub_zero] at hb hc
  have le : R ⊔ Submodule.span K {c} ≤ B.mulVecLin.ker := by
    unfold R P
    simp only [sup_le_iff,Submodule.span_singleton_le_iff_mem]
    exact ⟨⟨⟨he,hy⟩,hb⟩,hc⟩
  rw [top] at le
  ext i j
  have h : B *ᵥ Pi.single j 1 = 0 := le (Submodule.mem_top)
  simpa using congrFun h i

namespace Common
variable (C : Common a η)

theorem chosen [IsAlgClosed K] (A : Setting a η S v) (hr : Fintype.card I = 38)
    (one : finrank K (defects a η S v) = 1) :
    ∃ y b s c t, Separating η y b c ∧ C.Corrected b s ∧ C.Corrected c t := by
  obtain ⟨y,out,all⟩ := C.corrections A hr one
  obtain ⟨b,c,good⟩ := choose_columns A.window.prep.hη out
  obtain ⟨α,s,hs⟩ := all b
  obtain ⟨β,t,ht⟩ := all c
  exact ⟨y,_,s,_,t,good α β,hs,ht⟩

end Common
end
end High39.Last
