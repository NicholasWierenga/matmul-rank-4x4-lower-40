module

public import RowSpan40
public import ScaleFirst40

@[expose] public section

/-! A chart with both row-span and physical restriction estimates.
All dimensions are for the rescaled formula, with a common centre. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}
variable {S : Set (V K)} {n : ℕ}

def regularNormal (a : Square K I) (η f : V K) : Prop :=
  5 ≤ finrank K (Rank344.Phys a η) → isFree (Rank344.Phys a η) f

theorem normal_open (a : Square K I) (η : V K) :
    OpenLine K {f | regularNormal a η f} := by
  by_cases h : 5 ≤ finrank K (Rank344.Phys a η)
  · simp only [regularNormal,h,true_implies]
    exact free_open _
  simp only [regularNormal,h,false_implies]
  intro x hx y
  simp

theorem normal_live (A : Data a η S n) : {f | regularNormal a η f}.Nonempty := by
  by_cases h : 5 ≤ finrank K (Rank344.Phys a η)
  · obtain ⟨f,hf⟩ := exists_free _ (physical_row_cap A.win.prep A.size.le) h
    exact ⟨f,fun _ => hf⟩
  exact ⟨0,fun high => False.elim (h high)⟩

structure Good (a : Square K I) (η : V K) (J : Chart K) (R : Test K)
    (f : V K) (n : ℕ) : Prop where
  rd : Ready a η J R f
  size : Fintype.card I = 39
  ker : J.mulVecLin.ker = Submodule.span K {f}
  dim : finrank K (Z3 a η J) = n
  safe : safeAmple (pts a η) J
  wide : wideRows a η f
  normal : regularNormal a η f

theorem choose_good [Infinite K] (A : Data a η S n) :
    ∃ f ∈ S, ∃ c J R, Good (a.rescale c) η J R f n := by
  obtain ⟨f,⟨hf,hw⟩,hn⟩ := meet_open _ _ (A.win.line.inter (wideRows_open a η))
    (normal_open a η) (meet_open _ _ A.win.line (wideRows_open a η) A.win.live
      (wideRows_live A.win.prep)) (normal_live A)
  obtain ⟨fn,c,J,R,hker,rd,safe⟩ := A.win.center f hf
  refine ⟨f,hf,c,J,R,rd,A.size,hker,(projected_dimension _ _ _ _ _ _ rd fn).trans
    (A.win.dim _ hf),safe,?_,?_⟩
  · unfold wideRows nullTests
    rw [space_rescale]
    exact hw
  unfold regularNormal
  rw [phys_scale]
  exact hn

abbrev starImage (a : Square K I) (η : V K) (J : Chart K) :=
  (Rank344.Phys a η).map (mulLeftLinearMap (Fin 4) K J)

theorem star_directions (hη : η ≠ 0) (C : Chart K) (hc : C ∈ starImage a η J)
    (θ : V K) : separableMap matrixTracePairing θ C ∈ restricted a η J := by
  obtain ⟨X,hX,rfl⟩ := hc
  refine ⟨_,a.conductorPhysicalSpace_separable_mem η hη Set.univ (by intros; trivial) X hX θ,?_⟩
  apply LinearMap.ext
  intro Y
  change separableMap matrixTracePairing θ X (Y*J) =
    separableMap matrixTracePairing θ (J*X) Y
  funext q
  rw [separableMap_apply,separableMap_apply,matrixTracePairing_apply,
    matrixTracePairing_apply,Matrix.mul_assoc]

namespace Good
variable (G : Good a η J R f n)
include G

theorem star_injective (hi : 5 ≤ finrank K (Rank344.E a η)) :
    Function.Injective ((mulLeftLinearMap (Fin 4) K J).domRestrict (Rank344.Phys a η)) := by
  rw [← Rank344.dim_phys] at hi
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro C hz
  change J*C.val = 0 at hz
  have col (i : Fin 4) : ∃ x : K, x • f = C.val *ᵥ Pi.single i 1 := by
    apply Submodule.mem_span_singleton.mp
    rw [← G.ker,LinearMap.mem_ker,mulVecLin_apply,mulVec_mulVec,hz,zero_mulVec]
  choose s hs using col
  have eq : vecMulVec f s = C.val := by
    ext i j
    simpa [vecMulVec_apply,mul_comm] using congrFun (hs j) i
  have sn := G.normal hi s (eq.symm ▸ C.property)
  exact Subtype.ext (eq.symm.trans (by rw [sn,vecMulVec_zero];rfl))

theorem star_dim (hi : 5 ≤ finrank K (Rank344.E a η)) :
    finrank K (starImage a η J) = finrank K (Rank344.E a η) := by
  rw [starImage,← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (G.star_injective hi),
    Rank344.dim_phys]

theorem row_bound :
    11 + 8 * finrank K (projected a η J) ≤ 3 * finrank K (M3 a η J * B0 a η) :=
  sharp_chart G.rd.core G.rd.hf G.wide _ (all_directions a η J G.rd.core.hη)

theorem star_bound (hi : 5 ≤ finrank K (Rank344.E a η)) :
    11 + 8 * finrank K (Rank344.E a η) ≤ 3 * finrank K (M3 a η J * B0 a η) := by
  have h := sharp_chart G.rd.core G.rd.hf G.wide (starImage a η J)
    (star_directions G.rd.core.hη)
  rwa [G.star_dim hi] at h

theorem at_five [Infinite K] (rect : RectBound K 3 33) (hd : 5 ≤ finrank K (D3 a η J)) :
    finrank K (M3 a η J * B0 a η) + finrank K (D3 a η J) ≤ 26 ∧
    finrank K (Rank344.D a η) ≤ 3 ∧ finrank K (Rank344.E a η) ≤ 6 ∧
    finrank K (projected a η J) ≤ 6 := by
  obtain ⟨cap,four,_⟩ := first_cap rect G.rd G.size
  have budget := extra_product G.rd.core G.size
  have row := G.row_bound
  have small : finrank K (Rank344.E a η) ≤ 6 := by
    by_contra! h
    have := G.star_bound (by omega)
    omega
  have := mt four (by omega)
  omega

end Good
end
end Length39.Small

#print axioms Length39.Small.choose_good
#print axioms Length39.Small.Good.at_five

