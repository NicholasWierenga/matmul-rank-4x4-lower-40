module

public import JointFive

@[expose] public section

/-! The fixed-row evaluation of the joint symmetrizers always
has rank at least two. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)
open Rank344
variable (η : V K) (J : Chart K)

theorem thin_Y (hη : η ≠ 0) (data : RowData (X:=JJ a η J) (family a η J) (jRows a η J))
    (u : P3 K) (small : finrank K (jRows a η J u).range ≤ 1) :
    finrank K ((Y a η J).flip u).range ≤ 1 := by
  let A := ((Y a η J).flip u).range
  let L := (jRows a η J u).range
  have sub (T : A) (v : P3 K) : (embH a η J hη T.val).val v ∈ L := by
    obtain ⟨d,e⟩ := T.property
    rw [← e]
    refine ⟨⟨_,rowLift_mem a η J (v ᵥ* J) d⟩,?_⟩
    change (v ᵥ* J) ᵥ* first a η J d u = rowLinearEquiv (J * first a η J d u) v
    rw [rowLinearEquiv_apply,vecMulLinear_apply,vecMul_vecMul]
  by_contra! high
  have all (v : P3 K) : finrank K L = 1 ∧ L ≤ blocked (family a η J) v := by
    let T := (evalH a η J v).domRestrict A
    have le : T.range ≤ L := by
      rintro _ ⟨x,rfl⟩
      rw [LinearMap.domRestrict_apply,← eval_embH _ _ _ hη]
      exact sub x v
    have hi := (Submodule.finrank_mono le).trans small
    have ne : T.ker ≠ ⊥ := by
      intro e
      have h := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=A) (V₂:=V K) T
      rw [e,finrank_bot] at h
      change 1 < finrank K A at high
      omega
    obtain ⟨x,hx,xn⟩ := T.ker.ne_bot_iff.mp ne
    let g := embH a η J hη x.val
    have pos : 0 < finrank K g.val.range := data.range_pos _ _ g (fun h =>
      xn (Subtype.ext (embH_inj _ _ _ hη (h.trans (map_zero _).symm))))
    have inc : g.val.range ≤ L := by rintro _ ⟨t,rfl⟩;exact sub x t
    have eq := Submodule.eq_of_le_of_finrank_le inc (small.trans pos)
    have kill : g.val v = 0 := by
      change jRows a η J v (embH a η J hη x.val) = 0
      rw [eval_embH]
      exact hx
    exact ⟨le_antisymm small (le_trans pos (Submodule.finrank_mono inc)),eq ▸ range_blocked g.property kill⟩
  exact data.free L (all 0).1 (fun v => (all v).2)

theorem narrow_kernel [IsAlgClosed K] (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 38) (u : P3 K) (un : u ≠ 0) :
    finrank K ((Y a η J).flip u).ker ≤ finrank K (jRows a η J u).range := by
  have fr := rd.core
  have hi := rows_inj _ _ fr.hR
  obtain ⟨x,hx⟩ := extra_row J hi
  let T := ((rowLift a η J x).flip u).domRestrict ((Y a η J).flip u).ker
  have sub : T.range ≤ (jRows a η J u).range := by
    rintro _ ⟨d,rfl⟩
    exact ⟨⟨_,rowLift_mem a η J x d.val⟩,rfl⟩
  have inj : Function.Injective T := by
    suffices h : ∀ d, T d = 0 → d = 0 from
      fun d e de => sub_eq_zero.mp (h _ (by rw [map_sub,de,sub_self]))
    intro d e
    have hz : J * first a η J d.val u = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp d.property)
    have hv : x ᵥ* first a η J d.val u = 0 := e
    have zero : first a η J d.val u = 0 := by
      apply rowLinearEquiv.injective
      rw [map_zero,rowLinearEquiv_apply]
      apply LinearMap.ext
      intro v
      have hm : v ∈ J.vecMulLinear.range ⊔ Submodule.span K {x} := by rw [hx];trivial
      obtain ⟨_,⟨w,rfl⟩,_,hg,rfl⟩ := Submodule.mem_sup.mp hm
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hg
      simp only [map_add,map_smul,vecMulLinear_apply,vecMul_vecMul,hz,hv,vecMul_zero,smul_zero,
        add_zero,LinearMap.zero_apply]
    have prod := gamma_first a η J d.val u
    rw [zero,map_zero] at prod
    rcases projected_nozero38 a η J rd.nonzero fr.hη fr.hgen hi fr.hg fr.h1 hr.le _
        ⟨u,rfl⟩ _ d.val.property prod.symm with hw|hd
    · exact (un (word_injective _ _ _ fr.hη hi (hw.trans (map_zero _).symm))).elim
    exact Subtype.ext (Subtype.ext hd)
  have le := Submodule.finrank_mono sub
  rwa [LinearMap.finrank_range_of_inj inj] at le

variable (R : Test K) (f : V K) [IsAlgClosed K]
variable (rd : Ready a η J R f) (hr : Fintype.card I = 38) (mx : Maximal a η)
variable (safe : safeAmple (pts a η) J) (hz : finrank K (Z3 a η J) = 5)
include rd hr mx safe hz

theorem wide5 (u : P3 K) (un : u ≠ 0) : finrank K (jRows a η J u).ker ≤ 2 := by
  obtain ⟨d,_,j⟩ := dimensions5 _ _ _ _ _ rd hr mx safe hz
  have low := narrow_kernel _ _ _ _ _ rd hr u un
  have h := ((Y a η J).flip u).finrank_range_add_finrank_ker
  have k := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=JJ a η J) (V₂:=V K) (jRows a η J u)
  by_contra! hbad
  have high := thin_Y _ _ _ rd.core.hη (data5 _ _ _ _ _ rd hr mx safe hz) u (by omega)
  omega

theorem onto5 : ∃ u, goodAt (family a η J) u ∧ Function.Bijective (jRows a η J u) := by
  have data := data5 _ _ _ _ _ rd hr mx safe hz
  obtain ⟨u,hu,inj⟩ := RowData.some_injective data (wide5 _ _ _ _ _ rd hr mx safe hz)
  have dim := (dimensions5 _ _ _ _ _ rd hr mx safe hz).2.2
  refine ⟨u,hu,inj,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [LinearMap.finrank_range_of_inj inj,dim,data.sd]

end
end Five39
#print axioms Five39.onto5
