module

public import PlaneFifteen

@[expose] public section

/-! Vanishing of a family on a plane forces exact product dimension
fifteen and full support on the plane. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)
open Rank38
variable (η : V K) (J : Chart K) (d : D3 a η J)

theorem extra_dim38 [Infinite K] (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 38) (hd : d ≠ 0) (u : P3 K) (hu : u ≠ 0)
    (hz : raw a η J d u = 0) : finrank K (extraTest a η J d).range = 12 := by
  classical
  let G := {i | d.val i ≠ 0}
  have top : groupCore a G = ⊤ := by
    by_contra h
    have hc : first a η J d u = 0 := by
      ext i j
      let x : V K := Pi.single j (1 : K)
      let p : groupCore a G := ⟨_,columns a η J d u x⟩
      have he : J.mulVecLin.domRestrict (groupCore a G) p =
          J.mulVecLin.domRestrict (groupCore a G) 0 := by
        rw [map_zero]
        change J *ᵥ (first a η J d u *ᵥ x) = 0
        rw [mulVec_mulVec,show J*first a η J d u = 0 from hz,zero_mulVec]
      have hv : first a η J d u *ᵥ x = 0 := congrArg Subtype.val (rd.core.hs G h he)
      simpa [x] using congrFun hv i
    have hi := rows_inj J R rd.core.hR
    have he := gamma_first a η J d u
    rw [hc,map_zero] at he
    rcases projected_nozero38 a η J rd.nonzero rd.core.hη rd.core.hgen hi
      rd.core.hg rd.core.h1 hr.le _ ⟨u,rfl⟩ _ d.property he.symm with h0|h0
    · exact hu (word_injective a η J rd.core.hη hi (h0.trans (map_zero _).symm))
    · exact hd (Subtype.ext h0)
  have full : Submodule.span K (a.U '' G) = ⊤ := by
    apply top_unique
    intro T ht
    clear ht
    induction T using Matrix.induction_on with
    | h_add X Y hX hY => exact Submodule.add_mem _ hX hY
    | h_std_basis i j c =>
      have hm : Pi.single i (1 : K) ∈ groupCore a G := by rw [top]; trivial
      have he : Matrix.single i j c = c • Matrix.single i j (1 : K) := by simp
      rw [he,Matrix.single_eq_single_vecMulVec_single]
      exact Submodule.smul_mem _ c (hm _)
  have inj : Function.Injective (extraTest a η J d) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X hX
    have eq : X*J = 0 := eq_zero_of_weighted_trace_products a.U d.val full (X*J)
      (fun i => congrFun hX i)
    rw [← Matrix.mul_one X,← rd.core.hR,← Matrix.mul_assoc,eq,Matrix.zero_mul]
  rw [LinearMap.finrank_range_of_inj inj]
  simp [Module.finrank_matrix]

theorem plane_equality [IsAlgClosed K] (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 38) (hz : finrank K (Z3 a η J) ≤ 3) (hd : d ≠ 0)
    (u v : P3 K) (ind : Independent u v) (hu : raw a η J d u = 0)
    (hv : raw a η J d v = 0) :
    finrank K (A2 a η J u v) = 15 ∧ omitted a η J u v = ∅ := by
  classical
  have hdim := extra_dim38 a η J d R f rd hr hd u ind.nx hu
  have ho := extra_orth a η J d u v hu hv
  have hsup := Submodule.finrank_mono ho
  rw [finrank_coordinateOrthogonal,hr] at hsup
  have hle := intersection_bound a η J d rd.core.hη
  have hk := (Submodule.finrank_map_le a.toCoefficients.gamma (projectedFiber a η J d)).trans
    (fiber_bound a η J d R rd.core.hR u v ind hu hv)
  have hlo := Submodule.finrank_mono hle
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (extraTest a η J d).range
    a.toCoefficients.gamma.range
  rw [a.finrank_range_gamma,Fintype.card_fin,hdim] at hs
  change finrank K (sumSpace a η J d) +
    finrank K ↥((extraTest a η J d).range ⊓ a.toCoefficients.gamma.range :
      Submodule K (I → K)) = 12+4*4 at hs
  have eq : finrank K (A2 a η J u v) = 15 := by
    have lim : ¬ finrank K (A2 a η J u v) ≤ 14 := too_small a η J u v R f rd hr hz ind
    omega
  refine ⟨eq,?_⟩
  have eq1 : sumSpace a η J d = coordinateOrthogonal (A2 a η J u v) := by
    apply Submodule.eq_of_le_of_finrank_le ho
    rw [finrank_coordinateOrthogonal,hr]
    omega
  have eq2 : (extraTest a η J d).range ⊓ a.toCoefficients.gamma.range =
      (projectedFiber a η J d).map a.toCoefficients.gamma := by
    apply Submodule.eq_of_le_of_finrank_le hle
    omega
  have fiber : (projectedFiber a η J d).map a.toCoefficients.gamma ≤
      (extraTest a η J d).range := eq2.symm.le.trans inf_le_left
  apply Set.eq_empty_of_forall_notMem
  intro i hi
  have mem : Pi.single i 1 ∈ sumSpace a η J d := by
    rw [eq1]
    have sub : A2 a η J u v ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
      apply Submodule.mul_le.mpr
      intro x hx y _
      have hl : M2 a η J u v ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
        apply Submodule.span_le.mpr
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl|h
        · exact hi.1
        · rw [Set.mem_singleton_iff.mp h]; exact hi.2
      change x i * y i = 0
      rw [show x i = 0 from hl hx,zero_mul]
    intro y hy
    change y ⬝ᵥ (Pi.single i 1) = 0
    rw [dotProduct_single,mul_one]
    exact sub hy
  obtain ⟨_,⟨A,rfl⟩,_,⟨C,rfl⟩,he⟩ := Submodule.mem_sup.mp mem
  have hc := unit_fiber a η J d rd.core.hη rd.core.hreg u ind.nx hu rd.core.h1 i A C he
  apply no_unit a η J d f rd.hf rd.hw fiber i
  rw [← he]
  exact Submodule.add_mem _ ⟨A,rfl⟩ (fiber ⟨C,hc,rfl⟩)

end
end Square39
