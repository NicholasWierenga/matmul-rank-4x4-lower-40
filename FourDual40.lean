module

public import FourNoAxis40
public import FourMixed40

@[expose] public section

/-! Twenty-six dual dimensions are necessary for four projected column maps. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open High39.Tests Length39.Projected
open scoped Classical
variable {n : ℕ}

theorem no_overlap [Infinite K] (rect : RectBound K 3 33) (A : Data a η S n)
    (hf : f ∈ S) (gen : PairFree a η f)
    (four : finrank K (projectedMaps a η f) = 4)
    (small : finrank K (chartSpan a η f) ≤ 25) :
    20 ≤ finrank K (chartBoth a η f) := by
  by_contra! low
  let H := coordinateHyperplane f
  have dim : 3 ≤ finrank K H := (show finrank K H = 3 from
    Nat.add_right_cancel (hyper_dim _ (A.win.center f hf).1)).ge
  have data (i : I) : finrank K (chartBoth a η f) = 19 ∧
      finrank K (chartSpan a η f) = 25 ∧
      chartTest a η f (Pi.single i 1) ∈ chartBoth a η f := by
    obtain ⟨w,wn,off,empty⟩ := clean_cut rect A hf gen i
    have wide := mixed_lower (projectedMaps a η f) H.subtype four dim H.subtype_injective
      w (fun e => wn (Subtype.ext e))
    have rank := overlap_drop (projectedMaps a η f) H.subtype four dim H.subtype_injective w low
    obtain ⟨u,v,all⟩ := tight_labels A small w wn rank 19 8 (by decide) wide (by rw [empty])
    exact ⟨u,v,all i off⟩
  have all (i : I) : chartTest a η f (Pi.single i 1) ∈ chartBoth a η f := (data i).2.2
  have le : chartSpan a η f ≤ chartBoth a η f := by
    rw [chart_eq]
    rintro _ ⟨z,rfl⟩
    have e : ∑ i, z i • (Pi.single i 1 : I → K) = z := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← e,map_sum]
    exact Submodule.sum_mem _ (fun i _ => by rw [map_smul];exact Submodule.smul_mem _ _ (all i))
  have h := Submodule.finrank_mono le
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I from A.size.symm ▸ (by decide : 0 < 39))
  rw [(data i).1,(data i).2.1] at h
  contradiction

theorem requires_twenty_six [IsAlgClosed K] (rect : RectBound K 3 33)
    (A : Data a η S 4) (hf : f ∈ S) (gen : PairFree a η f) (reg : RegularOutput a f)
    (four : finrank K (projectedMaps a η f) = 4) :
    26 ≤ finrank K (chartSpan a η f) := by
  by_contra! bad
  have small : finrank K (chartSpan a η f) ≤ 25 := Nat.le_of_lt_succ bad
  have big := no_overlap rect A hf gen four small
  obtain ⟨w,wn,d⟩ := evaluation_drop rect A.win A.size le_rfl hf four.le
  have test : testNumber a η w.val ≤ 1 := row_supported_one rect A hf w wn
  obtain ⟨u,v,all⟩ := tight_labels A small w wn d 20 7 (by decide) big (by omega)
  have B : Narrow a η S 4 f w :=
    ⟨A,rect,hf,reg,four,wn,projected_cap A.win A.size hf w wn,all⟩
  have empty := B.no_tests gen
  have e := (tight_labels A small w wn d 19 8 (by decide) ((by decide : 19 ≤ 20).trans big)
    (by rw [empty])).1
  omega

theorem jump_cost (G : Window a η S n) (hr : Fintype.card I = 39) (hf : f ∈ S) :
    finrank K (chartSpan a η f) + n ≤ 27 + finrank K (fullZ a η) := by
  let T := chartTest a η f
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ (G.center f hf).1
  have nz : f ⬝ᵥ v ≠ 0 := by rw [dotProduct_comm,hv];exact one_ne_zero
  have base : B0 a η ≤ T.ker := fun _ hz => killed (fun u _ => quiet_iff.mp (base_quiet G.prep hz) u)
  have sub : values (globalDefect a η) v f ≤ T.ker.map (B0 a η).mkQ := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,killed (fun u hu => kill G.prep hz v u hu),rfl⟩
  have lo := Submodule.finrank_mono sub
  have b := count_kernel (B0 a η).mkQ T.ker
  rw [Submodule.ker_mkQ,inf_eq_right.mpr base,b_dim _ _ G.prep.hη] at b
  have val := fibre_size (globalDefect a η) f v nz
  rw [global_ker G.prep.hη,global_fibre,G.dim f hf] at val
  unfold values at lo
  rw [global_fibre] at lo
  have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K)
    (V₂:=Space K (coordinateHyperplane f)) T
  rw [Module.finrank_fintype_fun_eq_card,hr] at dim
  rw [chart_eq]
  change finrank K T.range + n ≤ _
  exact (show ∀ a b c d e f : ℕ, a+b=39 → c+12=b → d≤c → d+e=f → a+f≤27+e by
    intros;omega) _ _ _ _ _ _ dim b lo val

theorem three_at_two [IsAlgClosed K] (rect : RectBound K 3 33) (A : Data a η S 4)
    (few : finrank K (fullZ a η) ≤ 2) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ f ∈ T, finrank K (projectedMaps a η f) ≤ 3 := by
  obtain ⟨U,op,ne,out⟩ := output_open A.win.prep.hn
  obtain ⟨L,ol,nl,gen⟩ := pair_open A.win.prep
  have hit := meet_open S U A.win.line op A.win.live ne
  refine ⟨(S ∩ U) ∩ L,(A.win.line.inter op).inter ol,
    meet_open _ _ (A.win.line.inter op) ol hit nl,fun _ h => h.1.1,?_⟩
  intro f h
  have low := Projected.jump_at_good A.win A.size (by omega) h.1.1 (out f h.1.2) (gen f h.2)
  by_contra! high
  have cost := requires_twenty_six rect A h.1.1 (gen f h.2) (out f h.1.2) (le_antisymm low high)
  have cap := jump_cost A.win A.size h.1.1
  omega

end
end Length39.Four

#print axioms Length39.Four.three_at_two
