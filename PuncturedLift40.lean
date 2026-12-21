module

public import ThreePlanes40

@[expose] public section

/-!
# Rotating the endpoint

A projected first word with a two-dimensional zero space forces
an inclusion for the full first words on the next cyclic ordering.
The possible discrepancy at one coordinate cancels by symmetry of the
product on that ordering.
-/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {u v : P3 K} {d : D3 a η J}

private theorem missing_orth [DecidableEq I] {i : I} (hi : i ∈ omitted a η J u v) :
    Pi.single i 1 ∈ coordinateOrthogonal (A2 a η J u v) := by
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

theorem first_in_line [Infinite K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (hk : J.mulVecLin.ker = Submodule.span K {f})
    (hd : d ≠ 0) (un : u ≠ 0) (hu : raw a η J d u = 0) :
    ∃ s : V K, s ≠ 0 ∧ a.toCoefficients.gamma (vecMulVec f s) = word a η J u * d.val := by
  let C := first a η J d u
  have col (j : Fin 4) : C *ᵥ Pi.single j 1 ∈ Submodule.span K {f} := by
    rw [← hk,LinearMap.mem_ker,mulVecLin_apply,mulVec_mulVec]
    change J * C = 0 at hu
    rw [hu,zero_mulVec]
  choose s hs using fun j => Submodule.mem_span_singleton.mp (col j)
  have eq : vecMulVec f s = C := by
    ext i j
    simpa [vecMulVec,mul_comm] using congrFun (hs j) i
  have he : a.toCoefficients.gamma (vecMulVec f s) = word a η J u * d.val :=
    by rw [eq]; exact gamma_first a η J d u
  refine ⟨s,?_,he⟩
  intro e
  rw [e,vecMulVec_zero,map_zero] at he
  have hi := rows_inj J R rd.core.hR
  have mul := Small.projected_nozero a η J rect rd.nonzero rd.core.hη rd.core.hgen hi
    rd.core.hg rd.core.h1 hr.le _ ⟨u,rfl⟩ _ d.property he.symm
  exact un (word_injective a η J rd.core.hη hi
    ((mul.resolve_right (fun h => hd (Subtype.ext h))).trans (map_zero _).symm))

/-- The center avoidance condition is the no-zero-divisor property in
the rotated coordinate system. -/
theorem rotated_regular (rd : Ready a η J R f) {s : V K} (sn : s ≠ 0) {A : M4 K}
    (zero : a.toCoefficients.gamma (vecMulVec f s) * a.toCoefficients.alpha A = 0) :
    A = 0 := by
  let G := {j : I | a.toCoefficients.gamma (vecMulVec f s) j = 0}
  let T := Submodule.span K ((fun j => (a.W j).transpose) '' G)
  have small : thirdRows a G = ⊥ := by
    apply rd.aw G
    intro p hp
    obtain ⟨q,hq⟩ := exists_dotProduct_eq_one _ sn
    let L := (dotProductBilin K K f).comp
      ((mulVecBilin K K).flip s)
    have vanish : T ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change f ⬝ᵥ ((a.W i).transpose *ᵥ s) = 0
      change trace (a.W i * vecMulVec f s) = 0 at hi
      rw [mul_vecMulVec,trace_vecMulVec] at hi
      rw [dotProduct_mulVec,vecMul_transpose]
      exact hi
    have mem : vecMulVec p q ∈ T := hp q
    have e : f ⬝ᵥ (vecMulVec p q *ᵥ s) = 0 := vanish mem
    rw [vecMulVec_mulVec,op_smul_eq_smul,hq,one_smul] at e
    exact (dotProduct_comm _ _).trans e
  have support : ∀ j ∉ G, a.rotate.rotate.reflect.toCoefficients.gamma A.transpose j = 0 := by
    intro j hj
    rw [show a.rotate.rotate.reflect.toCoefficients.gamma A.transpose j =
      a.toCoefficients.alpha A j from trace_transpose_mul (a.U j) A]
    exact (mul_eq_zero.mp (congrFun zero j)).resolve_left hj
  have eq (x : V K) : A.transpose *ᵥ x = 0 := by
    change A.transpose *ᵥ x ∈ (⊥ : Submodule K (V K))
    rw [← small]
    intro y
    rw [← Matrix.mul_vecMulVec]
    exact a.rotate.rotate.reflect.mul_mem_span_of_gamma_supported G A.transpose support _
  ext i j
  simpa using congrFun (eq (Pi.single i 1)) j

/-- The extra products contain every test with column direction f,
up to one possible missing coordinate. -/
theorem puncture [IsAlgClosed K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (hz : finrank K (Z3 a η J) ≤ 3) (hd : d ≠ 0)
    (hk : J.mulVecLin.ker = Submodule.span K {f})
    (ind : Independent u v) (hu : raw a η J d u = 0) (hv : raw a η J d v = 0) :
    ∃ i, ∀ s : V K, ∃ A : Test K, ∀ j ≠ i,
      extraTest a η J d A j = a.toCoefficients.gamma (vecMulVec f s) j := by
  classical
  let E := (extraTest a η J d).range
  let N := a.toCoefficients.gamma.range
  let L := (projectedFiber a η J d).map a.toCoefficients.gamma
  have he : finrank K E = 12 := Small.extra_dim a η J d rect R f rd hr hd u ind.nx hu
  have hn : finrank K N = 16 := by
    unfold N
    rw [a.finrank_range_gamma,Fintype.card_fin]
  have hl : finrank K L ≤ 5 := (Submodule.finrank_map_le _ _).trans
    (fiber_bound a η J d R rd.core.hR u v ind hu hv)
  have inL (s : V K) : a.toCoefficients.gamma (vecMulVec f s) ∈ L := by
    apply Submodule.mem_map_of_mem
    change J * vecMulVec f s ∈ (raw a η J d).range
    rw [mul_vecMulVec,rd.hf,zero_vecMulVec]
    exact Submodule.zero_mem _
  have sub : E ⊔ N ≤ coordinateOrthogonal (A2 a η J u v) := extra_orth a η J d u v hu hv
  have hi := Submodule.finrank_mono sub
  rw [finrank_coordinateOrthogonal,hr] at hi
  have ineq : E ⊓ N ≤ L := intersection_bound a η J d rd.core.hη
  have dim := Submodule.finrank_sup_add_finrank_inf_eq E N
  by_cases big : 5 ≤ finrank K ↥(E ⊓ N : Submodule K (I → K))
  · have eq := Submodule.eq_of_le_of_finrank_le ineq (hl.trans big)
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    refine ⟨i, fun s => ?_⟩
    obtain ⟨A,hA⟩ := (eq.ge (inL s)).1
    exact ⟨A, fun j _ => congrFun hA j⟩
  obtain h16 | ⟨h15,i,hi⟩ := plane_alternative a η J u v rect R f rd hr hz ind
  · omega
  have eq : E ⊔ N = coordinateOrthogonal (A2 a η J u v) := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [finrank_coordinateOrthogonal,hr]
    omega
  have unit : Pi.single i 1 ∈ E ⊔ N := eq.ge (missing_orth hi)
  obtain ⟨_,⟨A,rfl⟩,_,⟨C,rfl⟩,hAC⟩ := Submodule.mem_sup.mp unit
  have cmem : a.toCoefficients.gamma C ∈ L := Submodule.mem_map_of_mem
    (unit_fiber a η J d rd.core.hη rd.core.hreg u ind.nx hu rd.core.h1 i A C hAC)
  have nonmem : a.toCoefficients.gamma C ∉ E := by
    intro hm
    have e : Pi.single i 1 ∈ E := by rw [← hAC]; exact E.add_mem ⟨A,rfl⟩ hm
    obtain ⟨s,sn,hs⟩ := first_in_line rect rd hr hk hd ind.nx hu
    obtain ⟨X,hX⟩ := e
    have kill : a.toCoefficients.gamma (vecMulVec f s) * a.toCoefficients.alpha (X*J) = 0 := by
      rw [hs,mul_assoc,show d.val * a.toCoefficients.alpha (X*J) = Pi.single i 1 from hX]
      funext j
      by_cases e : j = i
      · subst j
        simp [show word a η J u i = 0 from hi.1]
      simp [Pi.single_eq_of_ne e]
    have ht := rotated_regular rd sn kill
    have ex := congrFun hX i
    change d.val i * a.toCoefficients.alpha (X*J) i = (Pi.single i 1 : I → K) i at ex
    simp [ht] at ex
  let P := (E ⊓ N) ⊔ Submodule.span K {a.toCoefficients.gamma C}
  have top : P = L := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le ineq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr cmem))
    change finrank K L ≤ finrank K P
    have rise := Submodule.finrank_lt_finrank_of_lt (show E ⊓ N < P from
      lt_of_le_not_ge le_sup_left fun back => nonmem
        (back ((show Submodule.span K {a.toCoefficients.gamma C} ≤ P from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton _)))).1)
    omega
  refine ⟨i, fun s => ?_⟩
  obtain ⟨_,⟨⟨X,rfl⟩,_⟩,y,hy,hxy⟩ := Submodule.mem_sup.mp (top.ge (inL s))
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨X - t • A, fun j hj => ?_⟩
  rw [map_sub,map_smul,← hxy,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
  have e := congrFun hAC j
  rw [Pi.single_eq_of_ne hj,Pi.add_apply] at e
  rw [eq_neg_of_add_eq_zero_left e,smul_neg,sub_neg_eq_add]

end
end Length39.Three
