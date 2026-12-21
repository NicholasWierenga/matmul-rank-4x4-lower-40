module

public import KernelLift40
public import CountLabels40

@[expose] public section

/-! A common row line leaves almost every label active. For larger row
spaces use direct reconstruction on a supported test parameter. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}

theorem smaller_code (a : Square K I) (η : V K) (S : Submodule K (V K)) :
    smallCode a η S ≤ fixedCode a η S := by
  rintro _ ⟨T,hT,rfl⟩
  let g := (coordinateHyperplane η).subtype.comp T
  let B := rowLinearEquiv.symm g
  have ev (x : V K) : x ᵥ* B = (T x).val := by
    have e := DFunLike.congr_fun (rowLinearEquiv.apply_symm_apply g) x
    rw [rowLinearEquiv_apply,vecMulLinear_apply] at e
    exact e
  refine ⟨B,⟨(mem_matricesInto _ _).mpr ?_,(Submodule.mem_iInf _).mpr ?_⟩,rfl⟩
  · rintro _ ⟨x,rfl⟩
    rw [vecMulLinear_apply,ev]
    exact (T x).property
  intro x
  have h : T x.val = 0 := (Submodule.mem_iInf _).mp hT x
  change x.val ᵥ* B = 0
  rw [ev,h]
  rfl

theorem large_code_support (fr : Frame a η J R) (S : Submodule K (V K))
    (low : finrank K S ≤ 3) :
    13 ≤ finrank K (Submodule.span K (a.U '' {i | active (fixedCode a η S) i})) := by
  let G := {i | active (fixedCode a η S) i}
  let L := Submodule.span K (a.U '' G)
  let F := coordinateHyperplane η
  let T := matricesInto (S:=Fin 4) F
  have pos : 1 ≤ finrank K (coordinateOrthogonal S) := by
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    exact (by decide : 1 ≤ 4 - 3).trans (Nat.sub_le_sub_left low 4)
  obtain ⟨x,hx,xn⟩ := Submodule.ne_bot_iff _ |>.mp (Submodule.one_le_finrank_iff.mp pos)
  have sub : T ≤ L := by
    apply le_trans _ (a.rotate.rotate.matricesInto_testParameters_le_span x xn G)
    intro B hB
    apply (mem_matricesInto _ _).mpr
    intro z hz
    have hf : z ∈ F := (mem_matricesInto _ _).mp hB hz
    apply (Coefficients.mem_supportedTestParameters _ _ _ _).mpr
    intro i hi
    by_contra nz
    exact hi ⟨a.toCoefficients.beta (vecMulVec x z),⟨_,outer_mem η S x hx z hf,rfl⟩,nz⟩
  have df : finrank K F = 3 := Nat.add_right_cancel (hyper_dim η fr.hη)
  have d : finrank K T = 12 := by unfold T;rw [finrank_matricesInto,df,Fintype.card_fin]
  have ne : T ≠ L := by
    intro eq
    have ne : G.Nonempty := by
      by_contra no
      have e : G = ∅ := Set.not_nonempty_iff_eq_empty.mp no
      unfold L at eq
      rw [e,Set.image_empty,Submodule.span_empty] at eq
      rw [eq,finrank_bot] at d
      contradiction
    obtain ⟨i,hi⟩ := ne
    have mem : a.U i ∈ T := eq.ge (Submodule.subset_span ⟨i,hi,rfl⟩)
    have zero : a.U i *ᵥ η = 0 := by
      funext j
      have hz : η ⬝ᵥ (Pi.single j 1 ᵥ* a.U i) = 0 :=
        (mem_matricesInto _ _).mp mem ⟨Pi.single j 1,rfl⟩
      rwa [dotProduct_comm,← dotProduct_mulVec,single_dotProduct,one_mul] at hz
    exact label_ne fr.h1 i (by rw [evaluatedAt,zero,mulVec_zero])
  have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne sub ne)
  change 13 ≤ finrank K L
  omega

theorem label_count [Infinite K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39) (G : Set I) :
    G.ncard ≤ 3 * (evalLabel a η J '' G).ncard := by
  classical
  let y := fun i : G => evalLabel a η J i.val
  let P := Finset.univ.image y
  have dim : P.card = (evalLabel a η J '' G).ncard := by
    rw [← Set.ncard_coe_finset,Set.image_eq_range]
    simp [P,y]
  have cap : (Finset.univ : Finset G).card ≤ 3 * P.card := by
    have maps : ∀ i ∈ (Finset.univ : Finset G), y i ∈ P :=
      fun i _ => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise maps]
    calc
      _ ≤ ∑ _v ∈ P, 3 := by
        apply Finset.sum_le_sum
        intro v _
        let F := Finset.univ.filter (fun i : G => y i = v)
        have le : Subtype.val '' (F : Set G) ⊆ {i | evalLabel a η J i = v} := by
          rintro _ ⟨i,hi,rfl⟩
          exact (Finset.mem_filter.mp hi).2
        have t := Set.ncard_le_ncard le
        rw [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset] at t
        exact t.trans (plane_missing rect rd hr _ (by
          intro i hi j hj m hm
          exact congrFun ((show evalLabel a η J i = v from hi).trans
            (show evalLabel a η J j = v from hj).symm) ⟨m,hm⟩))
      _ = _ := by simp [mul_comm]
  rwa [Finset.card_univ,dim,Set.fintypeCard_eq_ncard] at cap

theorem fixed_growth [Infinite K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39) (safe : safeAmple (pts a η) J)
    (S : Submodule K (V K)) (lo : 1 ≤ finrank K S) (hi : finrank K S ≤ 3) :
    3 * (4-finrank K S) + 3 ≤ finrank K (M3 a η J * fixedCode a η S) := by
  let D := fixedCode a η S
  let G := {i | active D i}
  have dim : finrank K D = 3 * (4-finrank K S) := code_dim a η S rd.core.hη
  rw [← dim]
  apply conic_growth rd.core safe D (by omega)
    (fun m hm d hd => rd.core.hnz m hm d (code_sub a η S hd))
  change _ ≤ (evalLabel a η J '' G).ncard
  by_cases h3 : finrank K S = 3
  · have d := support_directions a η J rect R f rd hr G (large_code_support rd.core S hi)
    omega
  have small : ∀ i ∈ Gᶜ, a.V i ∈ matricesInto (S:=Fin 4) S := by
    intro i h
    apply missing_rows a η rd.core.hη rd.core.hreg S (by omega) i
    rintro ⟨x,hx,xn⟩
    exact h ⟨x,smaller_code a η S hx,xn⟩
  have count := label_count rect rd hr G
  have sz := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,hr] at sz
  by_cases h2 : finrank K S = 2
  · have := Length39.row_plane a rd.nonzero hr.le Gᶜ S h2 small
    omega
  have := Length39.row_two a rect rd.nonzero hr.le Gᶜ S (by omega) small
  omega

end
end Length39.Small

#print axioms Length39.Small.fixed_growth
