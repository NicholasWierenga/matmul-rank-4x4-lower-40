module

public import ZeroClasses40

@[expose] public section

/-! At a rank-two evaluation, equality in the dual estimate puts all zero labels in the physical and diagonal space. This rules out every supported direction. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open High39.Tests Length39.Projected
open scoped Classical
variable {n : ℕ} {w : coordinateHyperplane f}

structure Narrow (a : Square K I) (η : V K) (S : Set (V K)) (n : ℕ) (f : V K)
    (w : coordinateHyperplane f) : Prop where
  data : Data a η S n
  rect : RectBound K 3 33
  center : f ∈ S
  regular : RegularOutput a f
  dim : finrank K (projectedMaps a η f) = 4
  nz : w ≠ 0
  rank : finrank K (rowQ a η f w).ker ≤ 2
  input : ∀ i, words a η w.val i = 0 → chartTest a η f (Pi.single i 1) ∈ chartBoth a η f

namespace Narrow
variable [Infinite K] (B : Narrow a η S n f w)
include B

omit [Infinite K] in
theorem val_dim : finrank K (Value a η f) = 4 :=
  (dual_dim _).trans B.dim

omit [Infinite K] in
theorem readings (i : I) (hi : words a η w.val i = 0) :
    ∃ R : Value a η f →ₗ[K] K, ∀ u : coordinateHyperplane f, ∀ x : V K,
      R (rowQ a η f u x) = words a η u.val i * (x ⬝ᵥ (a.W i *ᵥ f)) := by
  have mem := B.input i hi
  obtain ⟨_,⟨g,rfl⟩,_,⟨s,rfl⟩,e⟩ := Submodule.mem_sup.mp mem
  let T := unpack (projectedMaps a η f) g
  refine ⟨(dotProductBilin K K f).comp T,?_⟩
  intro u x
  have eq := congrArg (atPair u x) e
  rw [map_add] at eq
  change T (rowQ a η f u x) + (s ⬝ᵥ x) • u.val =
    readAt u.val x (dualTest a η (Pi.single i 1)) at eq
  rw [atom] at eq
  have h := congrArg (fun y => f ⬝ᵥ y) eq
  simp only [dotProduct_add,dotProduct_smul,show f ⬝ᵥ u.val = 0 from u.property,mul_zero,
    add_zero,smul_eq_mul] at h
  rw [dotProduct_comm f (x ᵥ* a.W i),← dotProduct_mulVec] at h
  exact h


theorem common_live : ∃ p : coordinateHyperplane f, Live a η p.val := by
  obtain ⟨p,_,_,_,_,live,_,pf,_⟩ := pair_of_units B.data.win B.data.size B.center
  exact ⟨⟨p,(dotProduct_comm _ _).trans pf⟩,live⟩


theorem separating (i : I) (hi : words a η w.val i = 0) :
    ∃ R : Value a η f →ₗ[K] K, (rowQ a η f w).range ≤ R.ker ∧
      finrank K R.ker ≤ 3 ∧
      ∀ u : coordinateHyperplane f, words a η u.val i = 0 → (rowQ a η f u).range ≤ R.ker := by
  let _ : AddCommGroup (projectedMaps a η f) := Submodule.addCommGroup (R:=K) _
  let _ : AddCommGroup (Value a η f) := LinearMap.addCommGroup
  obtain ⟨R,hR⟩ := B.readings i hi
  have vanish (u : coordinateHyperplane f) (hu : words a η u.val i = 0) :
      (rowQ a η f u).range ≤ R.ker := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [hR,hu,zero_mul])
  refine ⟨R,vanish w hi,?_,vanish⟩
  obtain ⟨p,hp⟩ := B.common_live
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ (B.regular.live i)
  have nz : R.ker ≠ ⊤ := by
    intro eq
    have z : R (rowQ a η f p x) = 0 := LinearMap.mem_ker.mp
      (show rowQ a η f p x ∈ R.ker by rw [eq]; trivial)
    rw [hR,hx,mul_one] at z
    exact hp i z
  have d := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr nz)
  rw [finrank_top,B.val_dim] at d
  exact Nat.le_of_lt_succ d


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
  apply output_three B.rect B.data B.regular L low
  intro i hi b hb
  obtain ⟨R,hR⟩ := B.readings i (off i hi)
  have inc : rowQ a η f y b ∈ U :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hb)
  obtain ⟨c,hc⟩ := inc
  have e := congrArg R hc
  rw [hR,hR,zero i hi,zero_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (live i hi)


theorem symmetric (gen : PairFree a η f) (i : I) (hi : words a η w.val i = 0) :
    (outsideClass a η w.val i).ncard ≤ 3 := by
  let _ : AddCommGroup (projectedMaps a η f) := Submodule.addCommGroup (R:=K) _
  let _ : AddCommGroup (Value a η f) := LinearMap.addCommGroup
  obtain ⟨z,sep,zf,zi⟩ := choose_axis (show w.val ≠ 0 from fun e => B.nz (Subtype.ext e))
    (B.data.win.center f B.center).1 (pts_nonzero B.data.win.prep i)
  let u : coordinateHyperplane f := ⟨z,zf⟩
  have zero : words a η u.val i = 0 := by rw [words_apply,dotProduct_comm];exact zi
  obtain ⟨R,h₁,d,h₂⟩ := B.separating i hi
  have cap := B.rank
  have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K)
    (V₂:=Value a η f) (rowQ a η f w)
  rw [show finrank K (V K) = 4 by simp [V]] at eq
  have cost : finrank K R.ker ≤ finrank K (rowQ a η f w).range + 1 :=
    (show ∀ k m j : ℕ, k ≤ 3 → m+j = 4 → j ≤ 2 → k ≤ m+1 by omega) _ _ _ d eq cap
  apply B.focus (fun _ h => h.1) w u R.ker h₁ (h₂ u zero) cost (fun _ h => h.1)
  intro j hj z
  exact hj.2 (same_at B.data.win.prep gen (show w.val ≠ 0 from fun e => B.nz (Subtype.ext e))
    sep w.property u.property i j hi zero hj.1 z)


theorem no_direction (gen : PairFree a η f) (p : V K)
    (core : p ∈ groupCore a {j | words a η w.val j = 0}) : p = 0 := by
  by_contra pn
  let G := {j | words a η w.val j = 0}
  have big : ¬ G.ncard ≤ 3 := fun h => pn (no_three a G h p core)
  obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr
    (show G ≠ ∅ from fun e => big (by rw [e,Set.ncard_empty];decide))
  obtain ⟨u,hu⟩ := unit_row B.data.win.prep
  have expr (j : I) (hj : words a η w.val j = 0) :
      (u ⬝ᵥ p) • pts a η j = p := by
    have few := B.symmetric gen j hj
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (on_axis B.data.win.prep j hj few pn core)
    have one : u ⬝ᵥ pts a η j = 1 := (words_apply _ _ _ _).symm.trans (congrFun hu j)
    have e : u ⬝ᵥ p = c := by rw [← hc,dotProduct_smul,one,smul_eq_mul,mul_one]
    rw [e,hc]
  have un : u ⬝ᵥ p ≠ 0 := fun h => pn ((expr i hi).symm.trans (by rw [h,zero_smul]))
  apply big
  apply small_class B.rect B.data i hi
  intro j hj v
  have eq := smul_right_injective (M:=V K) un ((expr i hi).trans (expr j hj).symm)
  rw [words_apply,words_apply,eq]


theorem no_tests (gen : PairFree a η f) :
    testNumber a η w.val = 0 := no_support a (B.no_direction gen)

end Narrow

end
end Length39.Four
