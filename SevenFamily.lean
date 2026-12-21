module

public import Preserve39
public import FullSize39
public import SevenStart

@[expose] public section

/-! Every projected space has dimension four on this open set.
An extra column relative to a three-dimensional full space
therefore supplies the anchor for the ratio argument. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}

namespace Family
variable [IsAlgClosed K] (A : Family a η S 7 v)
include A

theorem four (hf : f ∈ S) : finrank K (projectedMaps a η f) = 4 := by
  let H := coordinateHyperplane f
  let E := projectedMaps a η f
  let _ : AddCommGroup E := Submodule.addCommGroup (R:=K) (M:=H →ₗ[K] V K) _
  have dh : finrank K H = 3 := Nat.add_right_cancel (hyper_dim _ (A.window.center _ hf).1)
  apply le_antisymm (A.upper _ hf)
  by_contra! small
  have cap : finrank K E ≤ 3 := Nat.le_of_lt_succ small
  let T : H →ₗ[K] E →ₗ[K] V K := E.subtype.flip
  have high (u : H) (un : u ≠ 0) : 3 ≤ finrank K (T u).range :=
    A.projected_three rfl hf u un
  let _ : Nontrivial H := Module.nontrivial_of_finrank_pos (show 0 < finrank K H by rw [dh];decide)
  obtain ⟨u,un⟩ := exists_ne (0 : H)
  have d : finrank K E = 3 := le_antisymm cap
    ((high u un).trans (T u).finrank_range_le)
  obtain ⟨w,wn,x,xn,hx⟩ := rank_drop (K:=K) (A:=H) (X:=E) (Y:=V K) dh d (by simp [V]) T
  have lo := high w wn
  have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=E) (V₂:=V K) (T w)
  rw [d] at eq
  have bot : (T w).ker = ⊥ := Submodule.finrank_eq_zero.mp ((show ∀ l k : ℕ, 3 ≤ l → l+k=3 → k=0 by omega) _ _ lo eq)
  exact xn (bot.le (show x ∈ (T w).ker from hx))

omit [IsAlgClosed K] in
theorem plus (C : Common a η) (hf : f ∈ S) :
    fullZ a η ⊔ Submodule.span K {C.σ f} = atZ a η f := by
  apply Submodule.eq_of_le_of_finrank_le
  · exact sup_le (to_atZ a η f) ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.incident _))
  rw [Submodule.finrank_sup_span_singleton (C.genuine (A.window.center f hf).1),A.core,A.window.dim _ hf]

theorem extra (C : Common a η) (hf : f ∈ S) (small : finrank K (standard a η f) = 3) :
    ∃ y, restrict f (C.read y f) ∉ standard a η f := by
  by_contra! sub
  have le : projectedMaps a η f ≤ standard a η f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,y,rfl⟩
    obtain ⟨x,hx,w,hw,rfl⟩ := Submodule.mem_sup.mp ((A.plus C hf).ge hz)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    change restrict f (columns a η (x+c • C.σ f) y) ∈ standard a η f
    rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
    exact Submodule.add_mem _ ⟨_,full_in hx y,rfl⟩ (Submodule.smul_mem _ _ (sub y))
  have h := Submodule.finrank_mono le
  rw [small,A.four hf] at h
  contradiction

end Family
end
end Length39.Section
#print axioms Length39.Section.start
#print axioms Length39.Section.Family.full_size
#print axioms Length39.Section.Family.four
#print axioms Length39.Section.Family.extra
