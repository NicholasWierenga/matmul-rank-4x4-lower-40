module

public import IncidentFlag40

@[expose] public section

/-! At rank two the zero set of the multiplier accounts for the entire defect space of the incident centers if its defect line varies. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open High39.Last.Setting
variable {D : Submodule K (Maps K)} {w : coordinateHyperplane f}

theorem class_projection (p : Prepared a η) (T : Set (V K))
    (good : ∀ g ∈ T, g ⬝ᵥ v ≠ 0) : (pool a η T).map (B0 a η).mkQ ≤ defects a η T v := by
  obtain ⟨u,hu⟩ := unit_row p
  apply Submodule.map_le_iff_le_comap.mpr
  apply iSup_le
  intro g x hx
  have h : globalDefect a η x u ∈ defects a η T v := by
    rw [fibre_value _ _ _ hx v (good _ g.property) u]
    exact Submodule.smul_mem _ _ ⟨x,fibre_in _ _ g.property hx,rfl⟩
  change (B0 a η).mkQ (words a η u * x) ∈ _ at h
  rwa [hu,one_mul] at h

theorem supported_projection [Infinite K] (A : Jump a η S 4 v)
    (fixed : Settled a η S D) (hf : f ∈ S) (wn : w ≠ 0)
    (drop : 2 ≤ finrank K (rowQ a η f w).ker)
    (big : 2 ≤ finrank K (defects a η (atRow S w.val) v)) :
    (pool a η (atRow S w.val) ⊓ (LinearMap.mulLeft K (words a η w.val)).ker :
      Submodule K (I → K)).map (B0 a η).mkQ = defects a η (atRow S w.val) v := by
  let T := atRow S w.val
  let Y := pool a η T
  let M := LinearMap.mulLeft K (words a η w.val)
  let L := Y ⊓ M.ker
  let Q := (B0 a η).mkQ
  have rn : w.val ≠ 0 := fun h => wn (Subtype.ext h)
  have wn' : words a η w.val ≠ 0 :=
    fun h => rn (words_injective a η A.window.prep.hη (h.trans (map_zero _).symm))
  have d : finrank K (globalDefect a η).ker = 3 := by
    rw [global_ker A.window.prep.hη]
    exact Nat.add_right_cancel A.core
  have low : 6 + finrank K (defects a η T v) ≤ finrank K Y :=
    pencil_slice A.band d (coordinateHyperplane w.val)
      (Nat.add_right_cancel (hyper_dim _ rn)) ⟨f,hf,(dotProduct_comm w.val f).trans w.property⟩ big
  have hi : finrank K (Y.map M) ≤ 6 := incident_image A.window fixed hf w drop
  have z : (L ⊓ Q.ker : Submodule K (I → K)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact (A.window.prep.hnz _ (words_mem _ _ _) x
      ((Submodule.Quotient.mk_eq_zero _).mp hx.2) hx.1.2).resolve_left wn'
  have le : L.map Q ≤ defects a η T v :=
    (Submodule.map_mono (show L ≤ Y from inf_le_left)).trans
      (class_projection A.window.prep T (fun g hg => A.good g hg.1))
  have cost : finrank K (Y.map M) + finrank K L = finrank K Y := count_kernel M Y
  have dim := count_kernel Q L
  rw [z,finrank_bot,add_zero] at dim
  exact Submodule.eq_of_le_of_finrank_le le ((show ∀ m y k l : ℕ,
    m ≤ 6 → 6+k ≤ y → m+l=y → k ≤ l by omega) _ _ _ _ hi low cost |>.trans_eq dim.symm)

theorem kill_else (p : Prepared a η) {z : I → K} (hz : z ∈ fibre (globalDefect a η) f)
    (s : V K) (sn : f ⬝ᵥ s ≠ 0)
    (zero : answer a η s (words a η v * z) = 0) : words a η v * z ∈ quiet a η := by
  apply quiet_iff.mpr
  intro u
  let c := (f ⬝ᵥ u)/(f ⬝ᵥ s)
  have e : f ⬝ᵥ (u-c • s) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ sn,sub_self]
  have h := kill p hz v _ e
  change gammaOut a (words a η (u-c • s) * (words a η v * z)) = 0 at h
  change gammaOut a (words a η s * (words a η v * z)) = 0 at zero
  rw [map_sub,map_smul,sub_mul,smul_mul_assoc,map_sub,map_smul,zero,smul_zero,sub_zero] at h
  exact h

theorem generic_escape (G : Window a η S 4) (hf : f ∈ S) (wn : w ≠ 0) :
    ∃ s : V K, f ⬝ᵥ s ≠ 0 ∧ ∀ i, words a η w.val i = 0 → words a η s i = 0 := by
  let Z := {i | words a η w.val i = 0}
  obtain ⟨fn,c,J,R,hk,rd,_⟩ := G.center f hf
  have proper : evaluated a η Z ≠ ⊤ := by
    have sub : evaluated a η Z ≤ coordinateHyperplane w.val := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact (words_apply a η w.val i).symm.trans hi
    intro eq
    have d := hyper_dim _ (show w.val ≠ 0 from fun h => wn (Subtype.ext h))
    rw [top_unique (eq.ge.trans sub),finrank_top,Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at d
    contradiction
  have out : f ∉ evaluated a η Z := by
    intro h
    have inj := rd.core.hg Z (by rw [eval_rescale];exact proper)
    have inc : f ∈ evaluated (a.rescale c) η Z := by rw [eval_rescale];exact h
    have same : (⟨f,inc⟩ : evaluated (a.rescale c) η Z) = 0 :=
      inj (rd.hf.trans (map_zero _).symm)
    exact fn (congrArg Subtype.val same)
  obtain ⟨s,sn,good⟩ := separate_row _ _ out
  exact ⟨s,sn,fun i hi => by
    rw [words_apply,dotProduct_comm]
    exact good _ (Submodule.subset_span ⟨i,hi,rfl⟩)⟩

end
end Length39.Four
