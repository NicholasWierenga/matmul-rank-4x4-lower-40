module

public import ThreeAlign40

@[expose] public section

/-! A fixed three-space of physical maps drops rank on a hyperplane killing an active coordinate of the correction. This leaves room for fewer than eight dimensions of products. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open DefectRatio Length39.Section
variable {D : Submodule K (Maps K)}

namespace Twins
variable (P : Twins a η)

theorem choose_drop [IsAlgClosed K] (prep : Prepared a η) (dim : finrank K D = 3) (i : I) :
    ∃ u : V K, u ≠ 0 ∧ words a η u i = 0 ∧ finrank K (evalAt D u).range ≤ 2 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let H := coordinateHyperplane (pts a η i)
  have dh : finrank K H = 3 := Nat.add_right_cancel (hyper_dim _ (pts_nonzero prep i))
  obtain ⟨u,un,F,fn,z⟩ := rank_drop (K:=K) (A:=H) (X:=D) (Y:=V K) dh dim
    (by simp [V]) ((rowRead D).domRestrict H)
  have nz := Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr
    (show ∃ x ∈ (evalAt D u.val).ker, x ≠ 0 from ⟨F,z,fn⟩))
  refine ⟨u.val,fun e => un (Subtype.ext e),?_,?_⟩
  · rw [words_apply,dotProduct_comm];exact u.property
  exact (show ∀ r k d : ℕ, r+k=d → 1≤k → d=3 → r≤2 by omega)
    _ _ _ (evalAt D u.val).finrank_range_add_finrank_ker nz dim

omit [Fintype I] in
theorem into {B : M4 K} (nil : B *ᵥ η = 0) :
    B ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η) := by
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨x,rfl⟩
  change η ⬝ᵥ (x ᵥ* B) = 0
  rw [dotProduct_comm,← dotProduct_mulVec,nil,dotProduct_zero]

theorem read_q {C : Common a η} (R : Representation C D) : (B0 a η).mkQ R.q = C.q := by
  obtain ⟨f,fn⟩ := exists_ne (0 : V K)
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ fn
  let w : Common.Domain a η := (0,f)
  have e := C.merge_law w u
  have b : a.toCoefficients.beta (R.T w u) ∈ B0 a η := ⟨_,into (R.nil w u),rfl⟩
  have z : (B0 a η).mkQ (a.toCoefficients.beta (R.T w u)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr b
  rw [R.law,map_add,z,zero_add,show w.2 = f from rfl,dotProduct_comm f,hu,one_smul,one_smul] at e
  exact e

theorem lower_at (u : V K) (un : u ≠ 0) :
    8 ≤ finrank K (P.join.range.map (LinearMap.mulLeft K (words a η u))) := by
  let Y := P.join.range
  let Q := (B0 a η).mkQ
  let W := Submodule.span K {P.C.q} ⊔ Submodule.span K {P.D.q}
  have bound : finrank K W ≤ 2 := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {P.C.q})
      (Submodule.span K {P.D.q})
    rw [finrank_span_singleton P.C.nonzero,finrank_span_singleton P.D.nonzero] at e
    unfold W
    omega
  obtain ⟨r,ru⟩ := unit_row P.prep
  have sub : Y.map Q ≤ W := by
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    have h := P.law w r
    rw [ru,one_mul] at h
    unfold Q
    rw [h]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
  let M := LinearMap.mulLeft K (words a η u)
  let L := Y ⊓ M.ker
  have ker : (L ⊓ Q.ker : Submodule K (I → K)) = ⊥ := by
    have wn : words a η u ≠ 0 := fun e =>
      un (words_injective a η P.prep.hη (e.trans (map_zero _).symm))
    apply eq_bot_iff.mpr
    intro x hx
    exact (P.prep.hnz _ (words_mem _ _ u) x
      ((Submodule.Quotient.mk_eq_zero _).mp hx.2) hx.1.2).resolve_left wn
  have cap := count_kernel Q L
  rw [ker,finrank_bot,add_zero] at cap
  have low : finrank K L ≤ 2 := cap.ge.trans
    ((Submodule.finrank_mono ((Submodule.map_mono (show L ≤ Y from inf_le_left)).trans sub)).trans bound)
  have dim := count_kernel M Y
  have size : finrank K Y = 10 := (LinearMap.finrank_range_of_inj P.injective).trans P.ten
  rw [size] at dim
  exact (show ∀ a b : ℕ, b ≤ 2 → a+b=10 → 8 ≤ a by omega) _ _ low dim

theorem no_fixed [IsAlgClosed K] (dim : finrank K D = 3)
    (R : Representation P.C D) (U : Representation P.D D) : False := by
  have nz : R.q ≠ 0 := fun e => P.C.nonzero ((read_q R).symm.trans (by rw [e,map_zero]))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  obtain ⟨u,un,off,drop⟩ := choose_drop P.prep dim i
  let T : Domain a η →ₗ[K] M4 K :=
    ((LinearMap.applyₗ u).comp R.T).coprod
      (((LinearMap.applyₗ u).comp U.T).comp (LinearMap.inr K _ _))
  have eq (w : Domain a η) : T w = R.T w.1 u + U.T (0,w.2) u := rfl
  have nil (w : Domain a η) : T w ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η) :=
    into (by rw [eq,add_mulVec,R.nil,U.nil,add_zero])
  let L := coordinateOrthogonal (evalAt D u).range
  have kill (w : Domain a η) (s : V K) (hs : s ∈ L) : s ᵥ* T w = 0 := by
    apply blocked_matrix
    intro y
    apply hs
    refine ⟨⟨_,Submodule.add_mem D (R.cols w.1 y) (U.cols (0,w.2) y)⟩,?_⟩
    rw [eq,add_mulVec]
    rfl
  have small : finrank K T.range ≤ 6 := by
    apply (image_bound P.prep.hη T.range.subtype T.range.subtype_injective
      (by rintro ⟨_,w,rfl⟩;exact nil w) L (by rintro ⟨_,w,rfl⟩;exact kill w)).trans
    unfold L
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    exact (show ∀ d : ℕ, d ≤ 2 → (4-(4-d))*3 ≤ 6 by omega) _ drop
  let E := T.range.map a.toCoefficients.beta ⊔ (Submodule.span K {R.q} ⊔ Submodule.span K {U.q})
  let X := P.join.range.map (LinearMap.mulLeft K (words a η u))
  have sub : X ≤ E := by
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    have read : P.D.merge (0,w.2) = P.D.σ w.2 := by
      change (0 : I → K) + P.D.σ w.2 = _
      rw [zero_add]
    change words a η u * (P.C.merge w.1 + P.D.σ w.2) ∈ E
    rw [mul_add,← read,R.law,U.law,add_add_add_comm]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨_,⟨w,rfl⟩,?_⟩)
      (Submodule.mem_sup_right (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))))
    rw [eq,map_add]
  have low : 8 ≤ finrank K X := P.lower_at _ un
  have high : finrank K E ≤ 8 := (short_two_extra _ _ _).trans
    (Nat.add_le_add_right ((Submodule.finrank_map_le _ _).trans small) 2)
  have same := Submodule.eq_of_le_of_finrank_le sub (high.trans low)
  have mem : R.q ∈ E := Submodule.mem_sup_right
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  obtain ⟨x,_,e⟩ := same.ge mem
  change words a η u * x = R.q at e
  exact hi ((congrFun e.symm i).trans (by rw [Pi.mul_apply,off,zero_mul];rfl))

end Twins

theorem fixed_impossible [IsAlgClosed K] (P : Twins a η) (A : FixedCharts a η S D) : False := by
  obtain ⟨R⟩ := A.representation P.C
  obtain ⟨U⟩ := A.representation P.D
  exact P.no_fixed A.dim R U

end
end Length39.Four

#print axioms Length39.Four.fixed_impossible
