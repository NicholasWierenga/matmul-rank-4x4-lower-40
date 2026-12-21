module

public import SixRow40

@[expose] public section

/-! A generic chart supplies a rank-three row on every one of the label
hyperplanes. This argument also applies when the full dimension is five.
-/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace CleanRows
open High39.Growth SixRow High39.Tests Length39.Projected Length39.Joint
open scoped Classical

theorem disjoint_four (d : finrank K (planeValues a η) ≤ 4)
    (v : V K) (hv : finrank K (response a η v).ker ≤ 2)
    (s : V K) (h : diagonal K s ∈ (probes a η).range) : s = 0 := by
  obtain ⟨R,hR⟩ := h
  have eq (u x : V K) : R (normalizedRead a η u x) = (s ⬝ᵥ x) • u :=
    DFunLike.congr_fun (DFunLike.congr_fun hR u) x
  by_contra sn
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ sn
  have onto : Function.Surjective R := by
    intro u
    exact ⟨_,(eq u x).trans (by rw [dotProduct_comm,hx,one_smul])⟩
  have rd := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=planeValues a η) (V₂:=V K) R
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,show finrank K (V K) = 4 by simp [V]] at rd
  let H := coordinateHyperplane s
  let T := (normalizedRead a η v).domRestrict H
  have sub : T.range ≤ R.ker := by
    rintro _ ⟨y,rfl⟩
    change R (normalizedRead a η v y.val) = 0
    rw [eq,show s ⬝ᵥ y.val = 0 from y.property,zero_smul]
  have ker : T.ker.map H.subtype ≤ (response a η v).ker := by
    rw [← normal_kernel]
    rintro _ ⟨y,hy,rfl⟩
    exact hy
  have hi := (Submodule.finrank_mono ker).trans hv
  rw [Submodule.finrank_map_subtype_eq] at hi
  have lo := Submodule.finrank_mono sub
  have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=H) (V₂:=planeValues a η) T
  have hH : finrank K H + 1 = 4 := hyper_dim _ sn
  omega


theorem twenty [Infinite K] (A : Data a η S n) (full : 4 ≤ finrank K (fullZ a η))
    (hi : finrank K (planeValues a η) = 4) : finrank K (combined a η) = 20 := by
  obtain ⟨v,vn⟩ := exists_ne (0 : V K)
  have dh := response_two A.win.prep full v vn
  have eq := (response a η v).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at eq
  have h : finrank K (response a η v).ker ≤ 2 := by omega
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  have zero : (probes a η).range ⊓ (diagonal K).range = (⊥ : Submodule K (Double K)) := by
    apply eq_bot_iff.mpr
    rintro _ ⟨b,⟨s,rfl⟩⟩
    rw [disjoint_four hi.le v h s b,map_zero]
    exact Submodule.zero_mem _
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Double K)
    (probes a η).range (diagonal K).range
  rw [zero,finrank_bot,probe_size,hi,LinearMap.finrank_range_of_inj diagonal_inj,
    show finrank K (V K) = 4 by simp [V],add_zero] at eq
  exact eq

theorem force [Infinite K] (A : Data a η S n) (full : 4 ≤ finrank K (fullZ a η))
    (hi : finrank K (planeValues a η) = 4) (low : finrank K (dualTest a η).range ≤ 25)
    (hr : r ∈ lowRows a η) (small : Four.testNumber a η r ≤ 1) :
    1 ≤ finrank K (a.toCoefficients.supportedTests (ZeroSet a η r)) ∧
      ∀ i, words a η r i = 0 → dualTest a η (Pi.single i 1) ∈ combined a η := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  obtain ⟨x,hx,y,hy,xn,out⟩ := Four.two_members _ hr.2
  have sub : combined a η ≤ (dualTest a η).range := combined_sub A.win.prep.hη
  change finrank K (a.toCoefficients.supportedTests (ZeroSet a η r)) ≤ 1 at small
  have lo := pair_bound hr.1 (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy)
  have b := pair_cost a η r xn out
  have high : 7 ≤ finrank K ((dualTest a η).range.map (pairAt r x y)) := by omega
  obtain ⟨eq,_,_,cut⟩ := Four.sharp (K:=K) (X:=Double K) (Y:=Pair K)
    (pairAt r x y) sub 20 7 (twenty A full hi).ge low lo high rfl
  have yes : 7 + 1 ≤ 7 + finrank K (a.toCoefficients.supportedTests (ZeroSet a η r)) :=
    b.trans (Nat.add_le_add_right eq.le _)
  refine ⟨Nat.le_of_add_le_add_left yes,?_⟩
  intro i zi
  apply cut
  refine ⟨⟨_,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
  change (readAt r x (dualTest a η (Pi.single i 1)),readAt r y (dualTest a η (Pi.single i 1))) = 0
  rw [atom,atom,zi,zero_smul,zero_smul]
  rfl


local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

theorem read [Infinite K] (A : Data a η S n) (full : 4 ≤ finrank K (fullZ a η))
    (rect : RectBound K 3 33) (hf : f ∈ S) (gen : PairFree a η f)
    (low : finrank K (dualTest a η).range ≤ 25)
    (hi : finrank K (planeValues a η) = 4) (i : I)
    (mem : dualTest a η (Pi.single i 1) ∈ combined a η) : Reads a η i := by
  let prep := A.win.prep
  obtain ⟨_,⟨R,rfl⟩,_,⟨s,rfl⟩,e⟩ := Submodule.mem_sup.mp mem
  have val (v x : V K) :
      R (normalizedRead a η v x) + (s ⬝ᵥ x) • v = words a η v i • (x ᵥ* a.W i) := by
    have eq := congrArg (readAt v x) e
    rw [map_add,atom] at eq
    exact eq
  have zero : s = 0 := by
    by_contra sn
    obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ sn
    have sub : cutRows a η i ≤ R.range := by
      intro u hu
      have b := val u x
      rw [dotProduct_comm,hx,one_smul,show words a η u i = 0 from hu,zero_smul] at b
      exact ⟨-(normalizedRead a η u x),by rw [map_neg,eq_neg_of_add_eq_zero_left b,neg_neg]⟩
    have wide := Submodule.finrank_mono sub
    rw [cut_size prep] at wide
    obtain ⟨w,wn,van,empty⟩ := Four.clean_cut rect A hf gen i
    let v := w.val
    have vn : v ≠ 0 := fun e => wn (Subtype.ext e)
    have cap : finrank K (response a η v).ker ≤ 1 := by
      by_contra! high
      have l : 1 ≤ Four.testNumber a η w.val :=
        (force A full hi low (r:=v) ⟨vn,high⟩ (empty.le.trans (by decide))).1
      omega
    let H := coordinateHyperplane s
    let T := (normalizedRead a η v).domRestrict H
    have into : T.range ≤ R.ker := by
      rintro _ ⟨y,rfl⟩
      have b := val v y.val
      rw [van,zero_smul,show s ⬝ᵥ y.val = 0 from y.property,zero_smul,add_zero] at b
      exact b
    have ker : T.ker.map H.subtype ≤ (response a η v).ker := by
      rw [← normal_kernel]
      rintro _ ⟨y,hy,rfl⟩
      exact hy
    have le := (Submodule.finrank_mono ker).trans cap
    rw [Submodule.finrank_map_subtype_eq] at le
    have lo := Submodule.finrank_mono into
    have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=H) (V₂:=planeValues a η) T
    have hH : finrank K H + 1 = 4 := hyper_dim _ sn
    have rd := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=planeValues a η) (V₂:=V K) R
    omega
  exact ⟨R,fun v x => by simpa only [zero,zero_dotProduct,zero_smul,add_zero] using val v x⟩


end CleanRows
end
end Length39
#print axioms Length39.CleanRows.read
