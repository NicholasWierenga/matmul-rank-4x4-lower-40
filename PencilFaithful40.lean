module

public import ProductLower40
public import ProjectedNoZero40

@[expose] public section

/-! Every nonzero first word determines a nonzero symmetric family. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Square39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)
open Rank38
variable (η : V K) (J : Chart K) (d : D3 a η J)

theorem extra_dim [Infinite K] (rect : RectBound K 3 33) (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (hd : d ≠ 0) (u : P3 K) (hu : u ≠ 0)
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
    rcases projected_nozero a η J rect rd.nonzero rd.core.hη rd.core.hgen hi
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

variable {a η J} {R : Test K} {f : V K}

theorem pencil_faithful [Infinite K] (rect : RectBound K 3 33) (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (hz : finrank K (Z3 a η J) ≤ 4) :
    Function.Injective (pencil a η J) := by
  intro d₁ d₂ he
  apply sub_eq_zero.mp
  let d := d₁ - d₂
  have e : pencil a η J d = 0 := by rw [show d = d₁-d₂ from rfl,map_sub,he,sub_self]
  change d = 0
  have zero : raw a η J d = 0 := by
    apply LinearMap.ext
    intro v
    apply rowLinearEquiv.injective
    rw [LinearMap.zero_apply,map_zero]
    exact DFunLike.congr_fun e v
  by_contra hd
  obtain ⟨v,vn⟩ := exists_ne (0 : P3 K)
  have hdim := Length39.Small.extra_dim a η J d rect R f rd hr hd v vn (by rw [zero,LinearMap.zero_apply])
  have hs := Submodule.finrank_mono (extra_orth_all d zero)
  rw [finrank_coordinateOrthogonal,hr] at hs
  have hi := (Submodule.finrank_mono (intersection_bound a η J d rd.core.hη)).trans
    ((Submodule.finrank_map_le a.toCoefficients.gamma _).trans (fiber_four d zero rd.core.hR))
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (extraTest a η J d).range
    a.toCoefficients.gamma.range
  rw [a.finrank_range_gamma,Fintype.card_fin,hdim] at eq
  have lo := product_sixteen rd.core hr hz
  unfold sumSpace at hs
  omega

end
end Length39.Small

#print axioms Length39.Small.pencil_faithful
