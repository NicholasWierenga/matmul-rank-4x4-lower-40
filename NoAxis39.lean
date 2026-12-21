module

public import NarrowFocus39
public import SecondRow39
public import PairFree39

@[expose] public section

/-! The blocked direction classes have small complements. A
supported column direction would put all blocked labels on a
single axis, forcing their total size to be at most three. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Tests

namespace Drop
variable [IsAlgClosed K] {w : coordinateHyperplane f} (B : Drop a η S f w)
include B

theorem symmetric (gen : PairFree a η f) (i : I) (hi : words a η w.val i = 0) :
    (outsideClass a η w.val i).ncard ≤ 3 := by
  let _ : AddCommGroup (projectedMaps a η f) := Submodule.addCommGroup (R:=K) _
  let _ : AddCommGroup (Value a η f) := LinearMap.addCommGroup
  obtain ⟨u,zero,_,sep⟩ := B.good_cut i
  obtain ⟨R,h₁,d,h₂⟩ := B.separating i hi
  have cap := B.theory.rank w B.nz
  have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K)
    (V₂:=Value a η f) (rowQ a η f w)
  rw [show finrank K (V K) = 4 by simp [V]] at eq
  have cost : finrank K R.ker ≤ finrank K (rowQ a η f w).range + 1 :=
    (show ∀ k m j : ℕ, k ≤ 4 → m+j = 4 → j ≤ 1 → k ≤ m+1 by omega) _ _ _ d eq cap
  apply B.focus (fun _ h => h.1) w u R.ker h₁ (h₂ u zero) cost (fun _ h => h.1)
  intro j hj z
  exact hj.2 (same_at B.window.prep gen (show w.val ≠ 0 from fun e => B.nz (Subtype.ext e))
    sep w.property u.property i j hi zero hj.1 z)

theorem common (i : I) (all : ∀ j, words a η w.val j = 0 → same a η i j) :
    {j | words a η w.val j = 0}.ncard ≤ 3 := by
  let _ : AddCommGroup (projectedMaps a η f) := Submodule.addCommGroup (R:=K) _
  let _ : AddCommGroup (Value a η f) := LinearMap.addCommGroup
  obtain ⟨u,zero,inj,_⟩ := B.good_cut i
  obtain ⟨p,live⟩ := B.common_live
  have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K)
    (V₂:=Value a η f) (rowQ a η f u)
  rw [inj,finrank_bot,show finrank K (V K) = 4 by simp [V],add_zero] at eq
  refine B.focus (fun _ h => h) u p ⊤ le_top le_top ?_ ?_ (fun j _ => live j)
  · rw [finrank_top,B.val_dim,eq]
  exact fun j hj => (all j hj u.val).symm.trans zero

theorem no_direction (gen : PairFree a η f) (p : V K)
    (core : p ∈ groupCore a {j | words a η w.val j = 0}) : p = 0 := by
  by_contra pn
  let G := {j | words a η w.val j = 0}
  have big : ¬ G.ncard ≤ 3 := fun h => pn (no_three a G h p core)
  obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr
    (show G ≠ ∅ from fun e => big (by rw [e,Set.ncard_empty];decide))
  obtain ⟨u,hu⟩ := unit_row B.window.prep
  have expr (j : I) (hj : words a η w.val j = 0) :
      (u ⬝ᵥ p) • pts a η j = p := by
    have few := B.symmetric gen j hj
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (on_axis B.window.prep j hj few pn core)
    have one : u ⬝ᵥ pts a η j = 1 := (words_apply _ _ _ _).symm.trans (congrFun hu j)
    have e : u ⬝ᵥ p = c := by rw [← hc,dotProduct_smul,one,smul_eq_mul,mul_one]
    rw [e,hc]
  have un : u ⬝ᵥ p ≠ 0 := fun h => pn ((expr i hi).symm.trans (by rw [h,zero_smul]))
  apply big
  apply B.common i
  intro j hj v
  have eq := smul_right_injective (M:=V K) un ((expr i hi).trans (expr j hj).symm)
  rw [words_apply,words_apply,eq]

end Drop
end
end Length39.Projected
