module

public import RepresentationSix39

@[expose] public section

/-! The correction is quiet. If a table vanishes, the correction
is supported on a single multiplier class with at most four labels.
The crossed rank estimate leaves a rank-two reading off that class. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)}
open High39.Last DefectRatio
variable {D : Submodule K (Maps K)}

namespace Representation
variable {C : Common a η} (L : Representation C D)
variable {N : Submodule K (I → K)} (P : Reduction (Rank344.M a η) N)
  (inside : C.merge.range ≤ conductor N (Rank344.M a η)) (prep : Prepared a η)


theorem base (w : Common.Domain a η) (u : V K) :
    L.T w u ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η) := by
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨x,rfl⟩
  change η ⬝ᵥ (x ᵥ* L.T w u) = 0
  rw [dotProduct_comm,← dotProduct_mulVec,L.nil,dotProduct_zero]

include prep in
theorem quiet_q : L.q ∈ quiet a η := by
  apply quiet_iff.mpr
  intro u
  let F := dotProductBilin K K u
  have ne : F.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨f,hf,fn⟩ := (Submodule.ne_bot_iff _).mp ne
  obtain ⟨p,hp⟩ := exists_dotProduct_eq_one _ fn
  let x : Common.Domain a η := (0,f)
  have fu : x.2 ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans hf
  have fp : x.2 ⬝ᵥ p = 1 := (dotProduct_comm _ _).trans hp
  have silent (v w : V K) :
      gammaOut a (words a η v * a.toCoefficients.beta (L.T x w)) = 0 :=
    quiet_iff.mp (base_quiet prep ⟨_,L.base x w,rfl⟩) v
  have eq := congrArg (gammaOut a)
    (mul_left_comm (words a η u) (words a η p) (C.merge x))
  rw [L.law,L.law,fu,fp,zero_smul,one_smul,add_zero,mul_add,map_add,
    silent,silent,zero_add] at eq
  exact eq

include prep in
theorem small_q [Infinite K] (hr : Fintype.card I = 39) (ne : L.T.ker ≠ ⊥) :
    {i | L.q i ≠ 0}.ncard ≤ 4 := by
  obtain ⟨w,hw,wn⟩ := (Submodule.ne_bot_iff _).mp ne
  obtain ⟨p,hp⟩ := unit_row prep
  have prop (u : V K) := L.value (w:=w) (p:=u) (by rw [LinearMap.mem_ker.mp hw];rfl)
  have ew := prop p
  rw [hp,one_mul] at ew
  have nz : (w.2 ⬝ᵥ p) ≠ 0 := fun e =>
    wn (C.merge_inj (ew.trans (by rw [e,zero_smul,map_zero])))
  have qn : L.q ≠ 0 := fun e =>
    wn (C.merge_inj (ew.trans (by rw [e,smul_zero,map_zero])))
  let G := {i | L.q i ≠ 0}
  have same : High39.Last.Class a η G := by
    rintro i hi j hj _ ⟨B,hB,rfl⟩
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η prep.hη ⟨B,hB⟩
    rw [← show (hyperplaneInput η u).val = B from congrArg Subtype.val hu]
    have act (k : I) (hk : k ∈ G) : words a η u k * (w.2 ⬝ᵥ p) = w.2 ⬝ᵥ u := by
      have e := prop u
      rw [ew] at e
      apply mul_right_cancel₀ (show L.q k ≠ 0 from hk)
      rw [mul_assoc]
      exact congrFun e k
    exact mul_right_cancel₀ nz ((act i hi).trans (act j hj).symm)
  have live : coordinateSection K (quiet a η) G ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨L.q,mem_coordinateSection.mpr
      ⟨L.quiet_q prep,fun i hi => not_not.mp hi⟩,qn⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp qn
  exact ordinary_size prep hr same le_rfl live i hi

include prep in
theorem wide_off [Infinite K] (hr : Fintype.card I = 39) (ne : L.T.ker ≠ ⊥) :
    ∃ i, L.q i = 0 ∧ 2 ≤ finrank K (middle a η i).range := by
  classical
  by_contra! all
  let G := {i | L.q i ≠ 0}
  have top : G.ncard ≤ 4 := L.small_q prep hr ne
  have size : finrank K (coordinateHyperplane η) = 3 := Nat.add_right_cancel (hyper_dim _ prep.hη)
  have le : ∑ i, finrank K (rowImage a i (coordinateHyperplane η)) ≤
      ∑ i : I, (1 + 2 * if i ∈ G then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    rw [rowImage,← LinearMap.range_domRestrict]
    change finrank K (middle a η i).range ≤ _
    split
    · exact (LinearMap.finrank_range_le _).trans_eq size
    next h => exact Nat.le_of_lt_succ (all _ (not_not.mp h))
  have lo := (crossed a _).trans le
  have cnt : (∑ i, if i ∈ G then 1 else (0 : ℕ)) = G.ncard := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact (Set.ncard_coe_finset (Finset.univ.filter (fun i => i ∈ G))).symm.trans
      (congrArg Set.ncard (by ext;simp))
  rw [size,Finset.sum_add_distrib,← Finset.mul_sum,cnt,Finset.sum_const,Finset.card_univ,hr,smul_eq_mul] at lo
  omega

end Representation
end
end Length39.Section
#print axioms Length39.Section.Representation.wide_off
