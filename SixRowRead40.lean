module

public import SixRowBudget40

@[expose] public section

/-! The projection chart supplies a direction of rank at least
three on each label hyperplane. It removes the diagonal summand
from any combined generator. -/

namespace Length39.SixRow
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f r s v : V K}

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

theorem read [Infinite K] (A : Data a η S 6) (full : finrank K (fullZ a η) = 6)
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
    obtain ⟨f,hf,cap⟩ := chart_cap A.win full.ge
    have fn := (A.win.center f hf).1
    obtain ⟨v,out,fv,pv⟩ := choose_axis sn fn (pts_nonzero prep i)
    have vn : v ≠ 0 := fun e => out (e.symm ▸ Submodule.zero_mem _)
    have van : words a η v i = 0 := by rw [words_apply,dotProduct_comm];exact pv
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
    have le := (Submodule.finrank_mono ker).trans (cap _ vn fv)
    rw [Submodule.finrank_map_subtype_eq] at le
    have lo := Submodule.finrank_mono into
    have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=H) (V₂:=planeValues a η) T
    have hH : finrank K H + 1 = 4 := hyper_dim _ sn
    have rd := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=planeValues a η) (V₂:=V K) R
    omega
  exact ⟨R,fun v x => by simpa only [zero,zero_dotProduct,zero_smul,add_zero] using val v x⟩


end
end Length39.SixRow

#print axioms Length39.SixRow.read

