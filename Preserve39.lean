module

public import KernelLoss39
public import FourFamily

@[expose] public section

/-! Generic restrictions preserve a space of at most four
maps containing the full maps. -/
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
variable (A : Family a η S n v)
include A

theorem free_center [Infinite K] (sub : fullMaps a η ≤ D) (small : finrank K D ≤ 4) :
    ∃ f ∈ S, fibre (K:=K) (X:=D) (Y:=V K) D.subtype f = ⊥ := by
  by_contra! bad
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨f,hf⟩ := A.window.live
  have fn := (A.window.center _ hf).1
  have dh : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ fn)
  obtain ⟨p,hp,pn⟩ := (coordinateHyperplane f).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by rw [dh];decide))
  let P := coordinateHyperplane p
  have dp : finrank K P = 3 := Nat.add_right_cancel (hyper_dim _ pn)
  have live : (S ∩ (P : Set (V K))).Nonempty := ⟨f,hf,(dotProduct_comm p f).trans hp⟩
  have big := three_ker (D:=D) _ (covers_slice S A.window.line P dp live) p
    (fun g hg => (dotProduct_comm g p).trans hg.2) (fun g hg => bad _ hg.1)
  have le : (evalAt (fullMaps a η) p).range ≤ (evalAt D p).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,sub x.property⟩,rfl⟩
  have high := (A.two pn).trans (Submodule.finrank_mono le)
  have eq := (evalAt D p).finrank_range_add_finrank_ker
  exact (show ∀ x y z : ℕ, 2 ≤ x → 3 ≤ y → x+y = z → z ≤ 4 → False by omega)
    _ _ _ high big eq small


theorem preserve [Infinite K] (sub : fullMaps a η ≤ D) (small : finrank K D ≤ 4) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ f ∈ T, finrank K (D.map (restrict f)) = finrank K D := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨f,hf,free⟩ := A.free_center sub small
  let W := wedge (K:=K) (X:=D) (Y:=V K) D.subtype v
  let P := {g | finrank K (W g).ker ≤ 0}
  have op : OpenLine K P := kernel_open W 0
  have eq (g : V K) (hg : g ∈ S) : (W g).ker =
      fibre (K:=K) (X:=D) (Y:=V K) D.subtype g :=
    wedge_ker (K:=K) (X:=D) (Y:=V K) D.subtype v g (A.good g hg)
  have fp : f ∈ P := by
    change finrank K (W f).ker ≤ 0
    rw [eq _ hf,free,finrank_bot]
  refine ⟨S ∩ P,A.window.line.inter op,⟨f,hf,fp⟩,Set.inter_subset_left,?_⟩
  rintro g ⟨hg,hp⟩
  have bot : (W g).ker = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hp)
  rw [eq g hg] at bot
  have inj : Function.Injective ((restrict g).domRestrict D) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro F h
    have mem : F ∈ fibre (K:=K) (X:=D) (Y:=V K) D.subtype g :=
      fun x hx => DFunLike.congr_fun h ⟨x,hx⟩
    exact (bot.le mem)
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj]



theorem saturate [Infinite K] (sub : fullMaps a η ≤ D) (four : finrank K D = 4)
    (inc : ∀ f ∈ S, D.map (restrict f) ≤ projectedMaps a η f) :
    ∃ T : Set (V K), Family a η T n v ∧ Settled a η T D := by
  obtain ⟨T,op,ne,le,dim⟩ := A.preserve sub four.le
  refine ⟨T,A.narrow op ne le,?_⟩
  intro f hf
  apply Submodule.eq_of_le_of_finrank_le (inc _ (le hf))
  rw [dim f hf,four]
  exact A.upper _ (le hf)

end Family
end
end Length39.Section
