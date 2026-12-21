module

public import SevenPool40

@[expose] public section

/-! On any diagonal direction the full mixed output has rank at most three on the seven-dimensional pool. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.DoubleColumn Length39.Projected
variable {θ : V K} {y : I → K}

def mixedOutput (a : Square K I) (η θ : V K) :
    (I → K) →ₗ[K] (V K × V K → M4 K) :=
  LinearMap.pi fun p => (gammaOut a).comp ((LinearMap.mulLeft K (words a η p.1)).comp
    (LinearMap.mulLeft K (words a θ p.2)))

def rowCode (K : Type*) [Field K] : Maps K →ₗ[K] (V K × V K → M4 K) :=
  LinearMap.pi fun p => ((vecMulVecBilin K K).flip p.2).comp (LinearMap.applyₗ p.1)

abbrev mixedWords (a : Square K I) (η θ : V K) :=
  EPool a η ⊓ (mixedOutput a η θ).ker

theorem output_in (G : Gap a η) (h : θ ∈ axes G) :
    (EPool a η).map (mixedOutput a η θ) ≤ (fullMaps a η).map (rowCode K) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply iSup_le
  intro f
  rw [global_fibre]
  intro x hx
  obtain ⟨F,hF,e⟩ := ExactChart.at_axis f.property G hx h
  exact ⟨F,hF,funext fun p => (e p.1 p.2).symm⟩

theorem JumpSet.mixed_big [CharZero K] [IsAlgClosed K] (A : JumpSet a η S)
    (rect : RectBound K 3 33) (G : Gap a η) (ht : θ ∈ axes G) :
    4 ≤ finrank K (mixedWords a η θ) := by
  have le := (Submodule.finrank_mono (output_in G ht)).trans
    ((Submodule.finrank_map_le _ _).trans_eq (A.three_maps rect))
  exact (show ∀ i j k : ℕ, i ≤ 3 → 7 ≤ k → i+j=k → 4 ≤ j by omega)
    _ _ _ le (A.seven rect G) (count_kernel (mixedOutput a η θ) (EPool a η))

theorem normalized_in (G : Gap a η) (z : I → K) (mem : z ∈ (dualTest a η).ker)
    (d : θ ∈ axes G) (zero : ∀ v, gammaOut a (words a θ v * z) = 0) :
    z ∈ pairTarget a η θ ⊔ Submodule.span K {normalized G} := by
  refine Submodule.mem_sup.mpr ⟨_,?_,_,Submodule.mem_span_singleton.mpr ⟨G.σ z,rfl⟩,
    sub_add_cancel _ _⟩
  apply both_mem _ (normalized_word G z mem)
  intro B hb
  have eq (v : V K) : vecMulVec (B *ᵥ θ) v = 0 := by
    rw [← mul_vecMulVec,← gammaOut_mul a,hb,mul_sub,map_sub]
    change gammaOut a (words a θ v * z) - gammaOut a (words a θ v * (G.σ z • normalized G)) = 0
    rw [mul_smul_comm,map_smul,normalized_value G d,zero,smul_zero,sub_zero]
  obtain ⟨v,vn⟩ := exists_ne (0 : V K)
  exact ((outerProduct_eq_zero_iff _ _).mp (eq v)).resolve_right vn

theorem mixed_right (G : Gap a η) (ht : θ ∈ axes G) (hy : y ∈ mixedWords a η θ)
    (u : V K) : words a θ u * y ∈ pairTarget a η θ ⊔ Submodule.span K {normalized G} := by
  have mem (w : V K) : words a θ w * y ∈ (dualTest a η).ker := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro v
    have zero : gammaOut a (words a η v * (words a θ w * y)) = 0 :=
      congrFun (LinearMap.mem_ker.mp hy.2) (v,w)
    change rowLinearEquiv (gammaOut a (words a η v * (words a θ w * y))) = 0
    rw [zero,map_zero]
  apply normalized_in G _ (mem _) ht
  have one (w : V K) : ∃ b : V K, ∀ v,
      gammaOut a (words a θ v * (words a θ w * y)) = vecMulVec b v := by
    let z := words a θ w * y
    obtain ⟨B,_,e⟩ := normalized_word G z (mem w)
    refine ⟨B *ᵥ θ,?_⟩
    intro v
    rw [← mul_vecMulVec,← gammaOut_mul a,e,mul_sub,map_sub]
    change gammaOut a (words a θ v * z) = gammaOut a (words a θ v * z) -
      gammaOut a (words a θ v * (G.σ z • normalized G))
    rw [mul_smul_comm,map_smul,normalized_value G ht,smul_zero,sub_zero]
  choose b law using one
  intro v
  rw [law]
  suffices b u = 0 by rw [this,zero_vecMulVec]
  by_cases un : u = 0
  · obtain ⟨w,wn⟩ := exists_ne (0 : V K)
    have h := (law u w).symm
    rw [un,map_zero,zero_mul,mul_zero,map_zero] at h
    rw [un]
    exact ((outerProduct_eq_zero_iff _ _).mp h).resolve_right wn
  obtain ⟨w,_,out⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr
    (show Submodule.span K {u} ≠ ⊤ from by
      intro h
      have d : finrank K (Submodule.span K {u}) = 1 := finrank_span_singleton un
      rw [h,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
      contradiction))
  obtain ⟨p,pw,pu⟩ := unit_separate w u out
  have he : vecMulVec (b u) w = vecMulVec (b w) u := by rw [← law,← law,mul_left_comm]
  have h := congrArg (fun M => M *ᵥ p) he
  simpa only [vecMulVec_mulVec,(dotProduct_comm w p).trans pw,
    (dotProduct_comm u p).trans pu,op_smul_eq_smul,one_smul,zero_smul] using h

theorem mixed_product (G : Gap a η) (ht : θ ∈ axes G) :
    (pairSource a η θ).range * mixedWords a η θ ≤ pairTarget a η θ ⊔ Submodule.span K {normalized G} := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨⟨u,v⟩,rfl⟩ y hy
  change (words a η u + words a θ v) * y ∈ _
  rw [add_mul]
  refine Submodule.add_mem _ ?_ (mixed_right G ht hy v)
  have mem : words a η u * y ∈ (dualTest a η).ker := pool_lifted a η u hy.1
  refine normalized_in G (words a η u * y) mem ht ?_
  intro w
  rw [mul_left_comm]
  exact congrFun (LinearMap.mem_ker.mp hy.2) (u,w)

end
end Length39.Four
