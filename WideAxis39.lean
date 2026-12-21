module

public import WideDrop39

@[expose] public section

/-! Excluding a common output direction for the zero labels. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Tests
namespace WideDrop
variable [IsAlgClosed K] {w : coordinateHyperplane f} (B : WideDrop a η S n f w)
include B


theorem focus {G : Set I} (off : ∀ i ∈ G, words a η w.val i = 0)
    (x y : coordinateHyperplane f) (Z : Submodule K (Value a η f))
    (one : (rowQ a η f x).range ≤ Z) (two : (rowQ a η f y).range ≤ Z)
    (cost : finrank K Z ≤ finrank K (rowQ a η f x).range + 1)
    (zero : ∀ i ∈ G, words a η x.val i = 0)
    (live : ∀ i ∈ G, words a η y.val i ≠ 0) : G.ncard ≤ 3 := by
  let _ : AddCommGroup (projectedMaps a η f) := Submodule.addCommGroup (R:=K) _
  let _ : AddCommGroup (Value a η f) := LinearMap.addCommGroup
  let U := (rowQ a η f x).range
  let T := U.mkQ.comp (rowQ a η f y)
  have sub : T.range ≤ Z.map U.mkQ := by
    rintro _ ⟨b,rfl⟩
    exact ⟨_,two ⟨b,rfl⟩,rfl⟩
  have sm : finrank K T.range ≤ 1 := by
    have h := count_kernel (K:=K) (X:=Value a η f) (Z:=Value a η f ⧸ U) U.mkQ Z
    rw [Submodule.ker_mkQ,inf_eq_right.mpr one] at h
    apply (Submodule.finrank_mono sub).trans
    exact (show ∀ a b c : ℕ, a + b = c → c ≤ b + 1 → a ≤ 1 by omega) _ _ _ h cost
  let L := coordinateOrthogonal T.ker
  have low : finrank K L ≤ 1 := by
    unfold L
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    have h := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K)
      (V₂:=Value a η f ⧸ U) T
    rw [show finrank K (V K) = 4 by simp [V]] at h
    exact (show ∀ k l : ℕ, k+l=4 → k ≤ 1 → 4-l ≤ 1 by omega) _ _ h sm
  apply B.support off L low
  intro i hi b hb
  obtain ⟨R,hR⟩ := B.readings i (off i hi)
  have inc : rowQ a η f y b ∈ U :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hb)
  obtain ⟨c,hc⟩ := inc
  have e := congrArg R hc
  rw [hR,hR,zero i hi,zero_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (live i hi)

end WideDrop

namespace WideDrop
variable [IsAlgClosed K] {w : coordinateHyperplane f} (B : WideDrop a η S n f w)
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

end WideDrop

end
end Length39.Projected
