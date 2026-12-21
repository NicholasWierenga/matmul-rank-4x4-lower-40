module

public import ModuloDrop40

@[expose] public section

/-! At each coordinate separately, choose a rank drop modulo the distinguished line. All words in the corresponding fixed line of matrices would then be supported on the point word. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {D : Submodule K (Maps K)} {C : Common a η}

namespace Pivot
variable (P : Pivot C D) (B : M4 K)

def corrected (u : V K) : Common.Domain a η →ₗ[K] M4 K :=
  ((LinearMap.applyₗ u).comp P.rep.T) +
    (((dotProductBilin K K u).comp (LinearMap.snd K (fullZ a η) (V K))).smulRight B)

theorem corrected_at (u : V K) (w : Common.Domain a η) :
    P.corrected B u w = P.rep.T w u + (w.2 ⬝ᵥ u) • B := by
  rw [dotProduct_comm]
  rfl

theorem corrected_law (eq : a.toCoefficients.beta B = P.rep.q - P.x)
    (u : V K) (w : Common.Domain a η) :
    words a η u * C.merge w =
      a.toCoefficients.beta (P.corrected B u w) + (w.2 ⬝ᵥ u) • P.x := by
  rw [P.corrected_at,map_add,map_smul,eq,smul_sub,add_assoc,sub_add_cancel]
  exact P.rep.law w u

theorem full_readout (eq : a.toCoefficients.beta B = P.rep.q - P.x)
    (u : V K) (un : u ≠ 0) : 6 ≤ finrank K (P.corrected B u).range := by
  have sub : (P.corrected B u).ker ≤ Submodule.span K {P.w} := by
    intro z hz
    apply P.point_kernel u un z (z.2 ⬝ᵥ u)
    rw [P.corrected_law B eq,LinearMap.mem_ker.mp hz,map_zero,zero_add]
  have pn : P.w ≠ 0 := fun e => P.nz (P.member.symm.trans (by rw [e,map_zero]))
  have cap := (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton pn)
  have d := (P.corrected B u).finrank_range_add_finrank_ker
  rw [seven_domain P.full] at d
  omega

theorem force_zero [IsAlgClosed K] (eq : a.toCoefficients.beta B = P.rep.q - P.x)
    (nil : B *ᵥ η = 0) (s : V K) (sn : s ≠ 0)
    (col : ∀ b, B *ᵥ b ∈ Submodule.span K {s})
    (F : D) (fn : F ≠ 0) (into : ∀ v, F.val v ∈ Submodule.span K {s})
    (y : V K) (ye : y ⬝ᵥ η = 0) (i : I) (off : P.x i = 0) :
    a.toCoefficients.beta (vecMulVec s y) i = 0 := by
  let L := Submodule.span K {s}
  obtain ⟨u,hu,un,drop⟩ := drop_mod_line P.three L (finrank_span_singleton sn)
    F fn into (coordinateHyperplane (pts a η i))
    (Nat.add_right_cancel (hyper_dim _ (pts_nonzero P.prep i)))
  have wi : words a η u i = 0 := by rw [words_apply,dotProduct_comm];exact hu
  let E := L ⊔ (evalAt D u).range
  have cap : finrank K (box η E) ≤ 6 := (box_cap P.prep.hη E).trans
    (Nat.mul_le_mul_left 3 drop)
  have sub : (P.corrected B u).range ≤ box η E := by
    rintro _ ⟨w,rfl⟩
    rw [P.corrected_at]
    refine ⟨by rw [add_mulVec,smul_mulVec,P.rep.nil,nil,smul_zero,add_zero],?_⟩
    intro x
    rw [add_mulVec,smul_mulVec]
    exact Submodule.add_mem _
      (Submodule.mem_sup_right ⟨⟨_,P.rep.cols w x⟩,rfl⟩)
      (Submodule.mem_sup_left (L.smul_mem _ (col x)))
  have full := Submodule.eq_of_le_of_finrank_le sub (cap.trans (P.full_readout B eq u un))
  have sE : s ∈ E := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  obtain ⟨w,he⟩ := full.ge (box_pure sE ye)
  have h := congrFun (P.corrected_law B eq u w) i
  rw [Pi.mul_apply,wi,zero_mul,Pi.add_apply,Pi.smul_apply,off,smul_zero,add_zero,he] at h
  exact h.symm

include P in
theorem impossible [IsAlgClosed K] : False := by
  obtain ⟨B,nil,eq,s,sn,col,F,fn,into⟩ := P.corrected_line
  have dim : finrank K (coordinateHyperplane η) = 3 :=
    Nat.add_right_cancel (hyper_dim _ P.prep.hη)
  obtain ⟨y,hy,yn⟩ := (Submodule.ne_bot_iff _).mp
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (coordinateHyperplane η)))
  have ye : y ⬝ᵥ η = 0 := (dotProduct_comm y η).trans hy
  let z := a.toCoefficients.beta (vecMulVec s y)
  have mem : z ∈ B0 a η := by
    refine ⟨_,Twins.into ?_,rfl⟩
    rw [vecMulVec_mulVec,ye,op_smul_eq_smul,zero_smul]
  have vanish : words a η P.r * z = 0 := by
    funext i
    rw [Pi.mul_apply]
    by_cases xoff : P.x i = 0
    · rw [show z i = 0 from P.force_zero B eq nil s sn col F fn into y ye i xoff,mul_zero]
      rfl
    rw [show words a η P.r i = 0 from (mul_eq_zero.mp (congrFun P.zero i)).resolve_right xoff,zero_mul]
    rfl
  have wn : words a η P.r ≠ 0 := fun e =>
    P.rn (words_injective a η P.prep.hη (e.trans (map_zero _).symm))
  have h := (P.prep.hnz _ (words_mem _ _ P.r) _ mem vanish).resolve_left wn
  exact (not_or.mpr ⟨sn,yn⟩) ((outerProduct_eq_zero_iff _ _).mp
    (a.beta_injective (h.trans (map_zero _).symm)))

end Pivot

theorem fixed_rep_impossible [IsAlgClosed K] (p : Prepared a η)
    (d : finrank K (fullZ a η) = 3) (three : finrank K D = 3)
    (R : Representation C D) : False := by
  obtain ⟨P⟩ := pivot p d three R
  exact P.impossible

end
end Length39.Four

#print axioms Length39.Four.fixed_rep_impossible
