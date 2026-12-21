module

public import FourDrift40
public import FourCount40

@[expose] public section

/-! Two full dimensions are necessary at projected dimension four. Equality gives a fixed global plane of silent defects. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


namespace Drift
variable [Infinite K] (A : Drift a η S v)
include A

theorem not_full (hr : Fintype.card I = 39) (tr : Triples a η)
    (speaks : ¬ lifted a η S v ≤ quiet a η)
    (full : sat a η S v = lifted a η S v) : False := by
  classical
  let N := lifted a η S v
  have big := A.four speaks
  have close : finrank K N ≤ finrank K (inner a η S v) + 1 := by
    have := A.near 4 (by decide) le_rfl big
    unfold N
    omega
  obtain ⟨f,hf⟩ := A.window.live
  obtain ⟨r,rn,zero,parts⟩ := exception (N:=N) A.window.prep hr (A.window.center f hf).1
    ((Submodule.finrank_mono (show sat a η S v ≤ N from sat_le)).trans close)
  have eq : Rank344.M a η * conductor N (Rank344.M a η) = N := full
  rw [eq] at parts
  apply A.obstruction hf zero rn
  intro B
  let y := a.toCoefficients.beta B
  let C := Set.range (coordinateComponent N)
  let _ : Fintype C := Fintype.ofFinite C
  have sum : (∑ c : C, coordinateProjection K c.val y) = y :=
    sum_coordinateProjection_eq (fun c : C => c.val) (coordinateBlocks_pairwise_disjoint N)
      (fun i => ⟨⟨_,i,rfl⟩,mem_coordinateComponent_self N i⟩) y
  change answer a η r y ∈ N.map (answer a η r)
  rw [← sum,map_sum]
  apply Submodule.sum_mem
  rintro ⟨_,i,rfl⟩ _
  let G := coordinateComponent N i
  rcases parts i with same|dead
  · have cap : finrank K (N.map (coordinateProjection K G)) ≤ 2 := by
      rw [coordinateProjection_map_eq_section N G (coordinateComponent_stable N i)]
      exact A.class_cap speaks same i (mem_coordinateComponent_self N i)
    obtain ⟨x,hx,e⟩ := project_beta tr (show B0 a η ≤ N from base_in) G (Or.inl cap) B
    exact ⟨_,coordinateComponent_stable N i _ hx,congrArg (answer a η r) e⟩
  have z : words a η r * coordinateProjection K G y = 0 := by
    funext j
    by_cases hj : j ∈ G
    · simp [dead j hj]
    simp [hj]
  change gammaOut a (words a η r * coordinateProjection K G y) ∈ _
  rw [z,map_zero]
  exact Submodule.zero_mem _

theorem no_speech (rect : RectBound K 3 33) (hr : Fintype.card I = 39) (tr : Triples a η) :
    lifted a η S v ≤ quiet a η := by
  by_contra speaks
  have h := A.near 4 (by decide) le_rfl (A.four speaks)
  have near : finrank K (lifted a η S v) ≤ finrank K (inner a η S v) + 1 := by omega
  exact proper_count rect A.window.prep hr tr base_in near
    (A.upper.trans (Nat.add_le_add_left A.five 12))
    (lt_of_le_of_ne sat_le (A.not_full hr tr speaks))

theorem fixed (rect : RectBound K 3 33) (hr : Fintype.card I = 39) (tr : Triples a η) :
    finrank K (defects a η S v) = 2 ∧ finrank K (fullZ a η) = 2 := by
  have upper : finrank K (defects a η S v) ≤ 2 := by
    by_contra! big
    apply no_quiet rect A.window.prep hr base_in (A.no_speech rect hr tr)
    have hi := A.upper
    change (finrank K (lifted a η S v) ≤ 15 ∧
      finrank K (lifted a η S v) ≤ finrank K (inner a η S v) + 2) ∨
      (finrank K (lifted a η S v) ≤ 17 ∧
      finrank K (lifted a η S v) ≤ finrank K (inner a η S v) + 1)
    by_cases four : 4 ≤ finrank K (defects a η S v)
    · have := A.near 4 (by decide) le_rfl four
      have := A.five
      right
      omega
    have := A.near 3 le_rfl (by decide) big
    left
    omega
  obtain ⟨f,hf⟩ := A.window.live
  have lo := A.band.values_dim f hf
  rw [global_ker A.window.prep.hη] at lo
  have le : finrank K (values (globalDefect a η) v f) ≤ finrank K (defects a η S v) :=
    Submodule.finrank_mono (in_values hf)
  have core := A.core
  omega

theorem all_lifts (d : finrank K (defects a η S v) = 2)
    (x : V K) (y : QuotB a η) (hy : y ∈ defects a η S v) :
    tensor x y ∈ (globalDefect a η).range := by
  let P := (globalDefect a η).range.comap (tensor.flip y)
  have cover (f : V K) (hf : f ∈ S) : f ∈ P := by
    have dim := A.band.values_dim f hf
    have core := A.band.core
    have eq := Submodule.eq_of_le_of_finrank_le
      (show values (globalDefect a η) v f ≤ defects a η S v from in_values hf) (by omega)
    obtain ⟨z,hz,h⟩ := eq.ge hy
    change tensor f y ∈ (globalDefect a η).range
    rw [← h]
    refine ⟨(f ⬝ᵥ v) • z,?_⟩
    apply LinearMap.ext
    intro u
    change globalDefect a η ((f ⬝ᵥ v) • z) u = (f ⬝ᵥ u) • globalDefect a η z v
    rw [map_smul,LinearMap.smul_apply,fibre_value _ f z hz v (A.good f hf) u,
      smul_smul,mul_div_cancel₀ _ (A.good f hf)]
  have full : P = ⊤ := by
    by_contra ne
    obtain ⟨f,hf,out⟩ := A.window.line.avoid A.window.live (fun _ : Unit => P) (fun _ => ne)
    exact out () (cover f hf)
  exact full.ge (show x ∈ (⊤ : Submodule K (V K)) from trivial)

end Drift

theorem fixed_two [Infinite K] (rect : RectBound K 3 33) (A : Data a η S 4)
    (core : finrank K (fullZ a η) ≤ 2) :
    finrank K (fullZ a η) = 2 ∧
    ∃ W : Submodule K (QuotB a η), finrank K W = 2 ∧
      (∀ x y, y ∈ W → tensor x y ∈ (globalDefect a η).range) ∧
      extensionBy a η W ≤ quiet a η ∧
      10 ≤ finrank K (conductor (extensionBy a η W) (Rank344.M a η)) := by
  obtain ⟨f,hf⟩ := A.win.live
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ (A.win.center f hf).1
  let T := S ∩ {x | x ∉ coordinateHyperplane v}
  have ht : f ∈ T := ⟨hf,fun e => zero_ne_one ((show v ⬝ᵥ f = 0 from e).symm.trans hv)⟩
  have D : Drift a η T v := ⟨⟨A.win.prep,A.win.line.inter (outside_open _),⟨f,ht⟩,
    fun g hg => A.win.center _ hg.1,fun g hg => A.win.dim _ hg.1⟩,core,
    fun x h e => h.2 ((dotProduct_comm v x).trans e)⟩
  obtain ⟨d,e⟩ := D.fixed rect A.size A.triples
  refine ⟨e,_,d,D.all_lifts d,D.no_speech rect A.size A.triples,?_⟩
  have low := lifted_rank (globalDefect a η) _ (D.all_lifts d) _ (extension_iff A.win.prep _)
  rw [global_ker A.win.prep.hη,e,d] at low
  exact low

end
end Length39.Four

#print axioms Length39.Four.fixed_two
