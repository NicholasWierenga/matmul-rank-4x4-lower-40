module

public import FiveRequired

@[expose] public section

/-! The common column may be chosen where every labelsGroup of first
matrices has maximal evaluation rank. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

section
variable {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] (T : V K →ₗ[K] X →ₗ[K] Y)

omit [Fintype I] in
theorem best_rank :
    ∃ S : Set (V K), OpenLine K S ∧ S.Nonempty ∧
      ∀ η ∈ S, ∀ x, finrank K (T x).range ≤ finrank K (T η).range := by
  classical
  have ex : ∃ n : ℕ, ∃ y : V K, finrank K (T y).ker = n := ⟨_,0,rfl⟩
  obtain ⟨y,hy⟩ := Nat.find_spec ex
  refine ⟨_,kernel_open T (Nat.find ex),⟨y,hy.le⟩,?_⟩
  intro η hη x
  have e : finrank K (T η).ker ≤ finrank K (T x).ker := hη.trans (Nat.find_min' ex ⟨x,rfl⟩)
  have u := (T x).finrank_range_add_finrank_ker
  have v := (T η).finrank_range_add_finrank_ker
  omega

omit [Fintype I] in
theorem finite_inter [Infinite K] {ι : Type*} [Finite ι]
    (S : ι → Set (V K)) (op : ∀ i, OpenLine K (S i)) (ne : ∀ i, (S i).Nonempty) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ ∀ x ∈ T, ∀ i, x ∈ S i := by
  classical
  let _ := Fintype.ofFinite ι
  suffices aux : ∀ F : Finset ι, ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧
      ∀ x ∈ T, ∀ i ∈ F, x ∈ S i by
    obtain ⟨T,a,b,h⟩ := aux Finset.univ
    exact ⟨T,a,b,fun x hx i => h _ hx i (Finset.mem_univ i)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨Set.univ,fun _ _ _ => by simp,Set.univ_nonempty,by simp⟩
  | @insert i F _ ih =>
    obtain ⟨T,t,tn,h⟩ := ih
    refine ⟨S i ∩ T,(op i).inter t,meet_open _ _ (op i) t (ne i) tn,?_⟩
    intro x hx j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hx.1
    exact h _ hx.2 _ hj

end

abbrev labelsGroup (G : Set I) := Submodule.span K (a.U '' G)

def onGroup (G : Set I) : V K →ₗ[K] labelsGroup a G →ₗ[K] V K where
  toFun x := ((mulVecBilin K K).flip x).domRestrict (labelsGroup a G)
  map_add' := by intros;rw [map_add];rfl
  map_smul' := by intros;rw [map_smul];rfl

def Maximal (η : V K) : Prop :=
  ∀ G : Set I, ∀ x, finrank K (onGroup a G x).range ≤ finrank K (onGroup a G η).range

theorem maximal_open [Infinite K] :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ ∀ y ∈ T, Maximal a y := by
  classical
  choose S op ne good using fun G => best_rank (onGroup a G)
  obtain ⟨T,t,tn,h⟩ := finite_inter S op ne
  exact ⟨T,t,tn,fun x hx G => good G x (h x hx G)⟩

theorem group_range (G : Set I) (η : V K) : (onGroup a G η).range = evaluated a η G := by
  let F : M4 K →ₗ[K] V K := (mulVecBilin K K).flip η
  change (F.domRestrict (labelsGroup a G)).range = _
  rw [LinearMap.range_domRestrict,labelsGroup,Submodule.map_span,← Set.image_comp]
  rfl

theorem max_rescale (η : V K) (m : Maximal a η) (c : I → Kˣ) : Maximal (a.rescale c) η := by
  intro G x
  have eq (x : V K) : (onGroup (a.rescale c) G x).range = (onGroup a G x).range := by
    rw [group_range,group_range,eval_rescale]
  rw [eq,eq]
  exact m G x

end
end Five39
