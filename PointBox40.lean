module

public import SingularTables40

@[expose] public section

/-! For seven lifted words, at most one dimension can disappear upon multiplication by a nonzero row. At an evaluation of rank at most two the correction accounts for the possible seventh dimension. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {D : Submodule K (Maps K)} {C : Common a η}

def box (η : V K) (L : Submodule K (V K)) : Submodule K (M4 K) where
  carrier := {B | B *ᵥ η = 0 ∧ ∀ v, B *ᵥ v ∈ L}
  zero_mem' := ⟨zero_mulVec _,fun v => by rw [zero_mulVec];exact L.zero_mem⟩
  add_mem' := by
    intro A B ha hb
    refine ⟨by rw [add_mulVec,ha.1,hb.1,add_zero],fun v => ?_⟩
    rw [add_mulVec]; exact L.add_mem (ha.2 v) (hb.2 v)
  smul_mem' := by
    intro c A ha
    refine ⟨by rw [smul_mulVec,ha.1,smul_zero],fun v => ?_⟩
    rw [smul_mulVec];exact L.smul_mem _ (ha.2 v)

omit [Fintype I] in
theorem box_cap (hn : η ≠ 0) (L : Submodule K (V K)) :
    finrank K (box η L) ≤ 3 * finrank K L := by
  have cap := image_bound hn (box η L).subtype (box η L).subtype_injective
    (fun z => Twins.into z.property.1) (coordinateOrthogonal L)
    (fun z x hx => blocked_matrix (fun y => hx _ (z.property.2 y)))
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at cap
  exact cap.trans ((show ∀ d : ℕ, (4 - (4 - d))*3 ≤ 3*d by omega) _)

omit [Fintype I] in
theorem box_pure {L : Submodule K (V K)} {x y : V K} (hx : x ∈ L) (hy : y ⬝ᵥ η = 0) :
    vecMulVec x y ∈ box η L := by
  refine ⟨by rw [vecMulVec_mulVec,hy,op_smul_eq_smul,zero_smul],fun v => ?_⟩
  rw [vecMulVec_mulVec,op_smul_eq_smul]
  exact L.smul_mem _ hx

theorem near_product (p : Prepared a η) (C : Common a η) (r : V K) (rn : r ≠ 0) :
    finrank K ((poolBase C) ⊓ (LinearMap.mulLeft K (words a η r)).ker :
      Submodule K (I → K)) ≤ 1 := by
  let M := LinearMap.mulLeft K (words a η r)
  let L := poolBase C ⊓ M.ker
  have wn : words a η r ≠ 0 := fun h => rn (words_injective _ _ p.hη (h.trans (map_zero _).symm))
  have z : (L ⊓ B0 a η : Submodule K (I → K)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact (p.hnz _ (words_mem _ _ _) _ hx.2 hx.1.2).resolve_left wn
  have e := Submodule.finrank_sup_add_finrank_inf_eq L (B0 a η)
  rw [z,finrank_bot,b_dim _ _ p.hη] at e
  have base : B0 a η ≤ poolBase C := by
    intro x hx
    change (B0 a η).mkQ x ∈ Submodule.span K {C.q}
    rw [show (B0 a η).mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact Submodule.zero_mem _
  have low := Submodule.finrank_mono (show L ⊔ B0 a η ≤ poolBase C from sup_le inf_le_left base)
  have cap : finrank K (poolBase C) ≤ 13 := (extend_upper p.hη _).trans
    (by rw [finrank_span_singleton C.nonzero])
  change finrank K L ≤ 1
  omega

theorem large_product (p : Prepared a η) (dim : finrank K (fullZ a η) = 3) (C : Common a η)
    (r : V K) (rn : r ≠ 0) :
    6 ≤ finrank K (C.merge.range.map (LinearMap.mulLeft K (words a η r))) := by
  have sub : C.merge.range ≤ poolBase C :=
    (in_pool C p.hη).trans (conductor_le_of_one_mem _ _ p.h1)
  have low := (Submodule.finrank_mono
    (inf_le_inf_right (LinearMap.mulLeft K (words a η r)).ker sub)).trans (near_product p C _ rn)
  have e := count_kernel (LinearMap.mulLeft K (words a η r)) C.merge.range
  rw [LinearMap.finrank_range_of_inj C.merge_inj,seven_domain dim] at e
  omega

abbrev boxed (a : Square K I) (η : V K) (D : Submodule K (Maps K)) (r : V K) :=
  (box η (evalAt D r).range).map a.toCoefficients.beta

theorem box_plus (R : Representation C D) (r : V K) :
    C.merge.range.map (LinearMap.mulLeft K (words a η r)) ≤
      boxed a η D r ⊔ Submodule.span K {R.q} := by
  rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
  change words a η r * C.merge w ∈ _
  rw [R.law]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨R.T w r,?_,rfl⟩)
    (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
  exact ⟨R.nil w r,fun b => ⟨⟨_,R.cols w b⟩,rfl⟩⟩

theorem box_upper (p : Prepared a η) (R : Representation C D) (r : V K) :
    finrank K (boxed a η D r ⊔ Submodule.span K {R.q} : Submodule K (I → K)) ≤
      3 * finrank K (evalAt D r).range + 1 := by
  have nz : R.q ≠ 0 := fun e => C.nonzero ((Twins.read_q R).symm.trans (by rw [e,map_zero]))
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (boxed a η D r) (Submodule.span K {R.q})
  rw [finrank_span_singleton nz] at eq
  have cap : finrank K (boxed a η D r) ≤ 3 * finrank K (evalAt D r).range :=
    (Submodule.finrank_map_le _ _).trans (box_cap p.hη _)
  omega

theorem two_every (p : Prepared a η) (dim : finrank K (fullZ a η) = 3) (R : Representation C D)
    (r : V K) (rn : r ≠ 0) : 2 ≤ finrank K (evalAt D r).range := by
  have h := ((large_product p dim C _ rn).trans (Submodule.finrank_mono (box_plus R r))).trans
    (box_upper p R r)
  omega

theorem point_exists [IsAlgClosed K] (p : Prepared a η) (dim : finrank K (fullZ a η) = 3)
    (d : finrank K D = 3) (R : Representation C D) :
    ∃ w : Common.Domain a η, w ≠ 0 ∧ ∃ r : V K, r ≠ 0 ∧ words a η r * C.merge w = 0 := by
  have nz : R.q ≠ 0 := fun e => C.nonzero ((Twins.read_q R).symm.trans (by rw [e,map_zero]))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  obtain ⟨r,rn,off,drop⟩ := Twins.choose_drop p d i
  let M := LinearMap.mulLeft K (words a η r)
  let Y := C.merge.range
  let X := Y.map M
  let L := boxed a η D r ⊔ Submodule.span K {R.q}
  have sub : X ≤ L := box_plus R r
  have proper : X < L := by
    apply lt_of_le_not_ge sub
    intro back
    have h : R.q ∈ L := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    obtain ⟨z,hz,eq⟩ := back h
    change words a η r * z = R.q at eq
    exact hi ((congrFun eq.symm i).trans (by rw [Pi.mul_apply,off,zero_mul];rfl))
  have high : finrank K L ≤ 7 := (box_upper p R r).trans
    ((show ∀ n : ℕ, n≤2 → 3*n+1≤7 by omega) _ drop)
  have low := Submodule.finrank_lt_finrank_of_lt proper
  have e : finrank K X + finrank K ↥(Y ⊓ M.ker : Submodule K (I → K)) = 7 :=
    (count_kernel M Y).trans ((LinearMap.finrank_range_of_inj C.merge_inj).trans (seven_domain dim))
  obtain ⟨x,⟨⟨w,rfl⟩,z⟩,xn⟩ := (Submodule.ne_bot_iff _).mp
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K ↥(Y ⊓ M.ker : Submodule K (I → K))))
  exact ⟨w,fun h => xn (by rw [h,map_zero]),r,rn,z⟩

end
end Length39.Four
