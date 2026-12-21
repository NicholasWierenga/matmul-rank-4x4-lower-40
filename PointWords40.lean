module

public import PointBox40

@[expose] public section

/-! Replace the correction vector by a point word. The adjusted tables evaluate in six dimensions at every nonzero row. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {D : Submodule K (Maps K)} {C : Common a η}

structure Pivot (C : Common a η) (D : Submodule K (Maps K)) where
  prep : Prepared a η
  full : finrank K (fullZ a η) = 3
  three : finrank K D = 3
  rep : Representation C D
  x : I → K
  eq : (B0 a η).mkQ x = C.q
  r : V K
  rn : r ≠ 0
  zero : words a η r * x = 0
  w : Common.Domain a η
  member : C.merge w = x

theorem pivot [IsAlgClosed K] (p : Prepared a η) (dim : finrank K (fullZ a η) = 3)
    (d : finrank K D = 3) (R : Representation C D) : Nonempty (Pivot C D) := by
  obtain ⟨w,wn,r,rn,z⟩ := point_exists p dim d R
  obtain ⟨u,hu⟩ := unit_row p
  have law := C.merge_law w u
  rw [hu,one_mul] at law
  have nn : w.2 ⬝ᵥ u ≠ 0 := by
    intro h
    rw [h,zero_smul] at law
    have wn' : words a η r ≠ 0 := fun e =>
      rn (words_injective a η p.hη (e.trans (map_zero _).symm))
    have m := (p.hnz _ (words_mem _ _ r) _ ((Submodule.Quotient.mk_eq_zero _).mp law) z).resolve_left wn'
    exact wn (C.merge_inj (m.trans (map_zero _).symm))
  let c := (w.2 ⬝ᵥ u)⁻¹
  refine ⟨⟨p,dim,d,R,c • C.merge w,?_,r,rn,?_,c • w,map_smul _ _ _⟩⟩
  · rw [map_smul,law,smul_smul,show c * (w.2 ⬝ᵥ u) = 1 from inv_mul_cancel₀ nn,one_smul]
  rw [mul_smul_comm,z,smul_zero]

namespace Pivot
variable (P : Pivot C D)
include P

theorem nz : P.x ≠ 0 := fun h => C.nonzero (P.eq.symm.trans (by rw [h,map_zero]))

theorem eta_point (u : V K) : words a η u * P.x = (P.w.2 ⬝ᵥ u) • P.x := by
  let c := P.w.2 ⬝ᵥ u
  have base : words a η u * P.x - c • P.x ∈ B0 a η := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (B0 a η).mkQ (words a η u * P.x - c • P.x) = 0
    rw [map_sub,map_smul,P.eq,← P.member,C.merge_law,sub_self]
  have zero : words a η P.r * (words a η u * P.x - c • P.x) = 0 := by
    rw [mul_sub,mul_left_comm,mul_smul_comm,P.zero,mul_zero,smul_zero,sub_zero]
  have rn : words a η P.r ≠ 0 := fun e =>
    P.rn (words_injective a η P.prep.hη (e.trans (map_zero _).symm))
  exact sub_eq_zero.mp ((P.prep.hnz _ (words_mem _ _ _) _ base zero).resolve_left rn)

theorem unit (u : V K) (hu : words a η u = 1) : P.w.2 ⬝ᵥ u = 1 := by
  have h := P.eta_point u
  rw [hu,one_mul] at h
  exact smul_left_injective K P.nz (h.symm.trans (one_smul K _).symm)

theorem change_word : ∃ B : M4 K, B *ᵥ η = 0 ∧
    a.toCoefficients.beta B = P.rep.q - P.x ∧
    ∀ u, P.rep.T P.w u = -(P.w.2 ⬝ᵥ u) • B := by
  have sub : P.rep.q - P.x ∈ B0 a η := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (B0 a η).mkQ (P.rep.q - P.x) = 0
    rw [map_sub,Twins.read_q,P.eq,sub_self]
  obtain ⟨B,hB,e⟩ := sub
  refine ⟨B,base_zero hB,e,?_⟩
  intro u
  apply a.beta_injective
  have h := P.rep.law P.w u
  rw [P.member,P.eta_point] at h
  rw [map_smul,e,neg_smul,smul_sub,neg_sub,eq_sub_of_add_eq h.symm]

theorem point_kernel (u : V K) (un : u ≠ 0) (w : Common.Domain a η) (c : K)
    (h : words a η u * C.merge w = c • P.x) : w ∈ Submodule.span K {P.w} := by
  have dm : finrank K (Rank344.M a η) = 4 := by
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ P.prep.hη),Fintype.card_fin]
  obtain ⟨R⟩ := pool_reduction C P.prep dm
  have inside := in_pool C P.prep.hη
  have vanish (b : Common.Domain a η) (v : V K) (vn : v ≠ 0)
      (zero : R.π (words a η v * C.merge b) = 0) : b ∈ (R.π.comp C.merge).ker := by
    have wn : words a η v ≠ 0 := fun e =>
      vn (words_injective a η P.prep.hη (e.trans (map_zero _).symm))
    rw [R.comm _ (words_mem _ _ v)] at zero
    exact (R.good _ (words_mem _ _ _) _ ⟨_,inside ⟨b,rfl⟩,rfl⟩ zero).resolve_left wn
  have killed := vanish P.w P.r P.rn (by rw [P.member,P.zero,map_zero])
  have xzero : R.π P.x = 0 := by rw [← P.member];exact killed
  have sub := (Submodule.span_singleton_le_iff_mem _ _).mpr killed
  have pn : P.w ≠ 0 := fun e => P.nz (P.member.symm.trans (by rw [e,map_zero]))
  have eq := Submodule.eq_of_le_of_finrank_le sub
    ((R.lost C.merge C.merge_inj).trans_eq (finrank_span_singleton pn).symm)
  exact eq.ge (vanish w u un (by rw [h,map_smul,xzero,smul_zero]))

end Pivot

end
end Length39.Four
