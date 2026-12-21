module

public import FourFull344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


/-! Projecting the middle labels off the conic preserves their span.
Both possible failures of preservation are excluded by reconstruction. -/
namespace Chart
variable (c : Chart a η)

def onSet := {i | c.quad i = 0}
def offSet := {i | c.quad i ≠ 0}
abbrev middle (i : c.offSet) := a.V i.val

def restrict (U : Set I) : (I → K) →ₗ[K] (U → K) :=
  LinearMap.pi fun i => LinearMap.proj i.val

def divide : (I → K) →ₗ[K] (c.offSet → K) :=
  LinearMap.pi fun i => (c.quad i.val)⁻¹ • LinearMap.proj i.val

abbrev covered := first a η ⊓ (restrict (K:=K) c.onSet).ker
abbrev image := c.covered.map c.divide

theorem divide_iff (g x : V K) :
    Columns.value c.middle x g ∈ c.image ↔ c.quad * read a x g ∈ first a η := by
  constructor
  · rintro ⟨z,hz,eq⟩
    suffices z = c.quad * read a x g by rw [← this];exact hz.1
    funext i
    by_cases hi : c.quad i = 0
    · rw [Pi.mul_apply,hi,zero_mul]
      exact congrFun (LinearMap.mem_ker.mp hz.2) ⟨i,hi⟩
    have e : (c.quad i)⁻¹ * z i = g ⬝ᵥ (a.V i *ᵥ x) := congrFun eq ⟨i,hi⟩
    rw [Pi.mul_apply,read_eq,← e,mul_inv_cancel_left₀ hi]
  intro h
  refine ⟨_,⟨h,?_⟩,?_⟩
  · apply LinearMap.mem_ker.mpr
    funext i
    exact mul_eq_zero_of_left (show c.quad i.val = 0 from i.property) _
  funext i
  change (c.quad i.val)⁻¹ * (c.quad i.val * read a x g i.val) = g ⬝ᵥ (a.V i.val *ᵥ x)
  rw [inv_mul_cancel_left₀ (show c.quad i.val ≠ 0 from i.property),read_eq]

theorem no_flat (r : V K) (rn : r ≠ 0) (big : 4 ≤ Fintype.card c.offSet)
    (zero : Columns.image c.middle r = ⊥) : False := by
  have rows (i) (hi : i ∈ c.offSet) : a.V i ∈ matricesInto (S:=Fin 4) (Submodule.span K {r}) := by
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨v,rfl⟩
    apply Gen.line
    intro w hw
    have m : a.V i *ᵥ w ∈ Columns.image c.middle r := by
      apply le_iSup (fun j : c.offSet => (coordinateHyperplane r).map (c.middle j).mulVecLin)
        ⟨i,hi⟩
      exact ⟨w,hw,rfl⟩
    rw [zero,Submodule.mem_bot] at m
    rw [vecMulLinear_apply,← dotProduct_mulVec,m,dotProduct_zero]
  have b := second_row_line a c.h.hr _ _ rows (finrank_span_singleton rn)
  rw [Set.fintypeCard_eq_ncard] at big
  omega

variable [IsAlgClosed K] (thin : Gen.Thin a.V η)
include thin

theorem no_loss (r : V K) (out : η ∉ Columns.image c.middle r)
    (full : c.covered = first a η) : False := by
  let f := (vecMulBilin K K r).domRestrict (L a η)
  obtain ⟨T,hT,tn⟩ := f.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt
    (show finrank K (Three K) < finrank K (L a η) by
      have := six c.h
      rw [show finrank K (Three K) = 3 by simp [Three]]
      omega))
  obtain ⟨p,pn,sub⟩ := Submodule.exists_le_ker_of_notMem out
  obtain ⟨g,rfl⟩ := (dotProductEquiv K (Fin 4)).surjective p
  have zero : coeff a η g T.val = 0 := by
    funext i
    by_cases hi : c.quad i = 0
    · have dead : ¬ c.Live i := by
        rintro ⟨_,y,u,hn⟩
        have mem : c.d y.val u ∈ c.covered :=
          full.ge (le_mul_of_one_mem _ _ c.h.n.one (c.residual y u).1)
        exact hn (congrFun (LinearMap.mem_ker.mp mem.2) ⟨i,hi⟩)
      exact c.silent thin i hi dead _ (in_words (Submodule.mem_top (x:=g)) T.property)
    have hv : T.val *ᵥ points a η i ∈ coordinateHyperplane r := by
      change r ⬝ᵥ (T.val *ᵥ points a η i) = 0
      rw [dotProduct_mulVec,show r ᵥ* T.val = 0 from hT,zero_dotProduct]
    apply sub
    exact (le_iSup (fun j : c.offSet => (coordinateHyperplane r).map (c.middle j).mulVecLin)
      ⟨i,hi⟩) (Submodule.mem_map_of_mem hv)
  have e := reconstruct (a:=a) (η:=η) g T.val
  rw [zero,map_zero] at e
  exact tn (Subtype.ext ((smul_eq_zero.mp e.symm).resolve_left pn))

theorem lift_read (good : Columns.Good c.middle η) (g x : V K) :
    c.quad * read a x g ∈ first a η := by
  have le : finrank K c.image ≤ finrank K c.covered := Submodule.finrank_map_le _ _
  have hi : finrank K c.image ≤ 4 := le.trans
    ((Submodule.finrank_mono (show c.covered ≤ first a η from inf_le_left)).trans c.sizes.2)
  have fit (x) : Gen.Fits (Columns.value c.middle x) η c.image := by
    intro g hg
    apply (c.divide_iff g x).mpr
    exact c.quad_read x ⟨g,(dotProduct_comm _ _).trans hg⟩
  rcases good c.image hi fit with all | ⟨big,r,rn,out,sm⟩
  · exact (c.divide_iff g x).mp (all x g)
  have low : 4 ≤ finrank K c.image := by
    by_contra! h
    exact c.no_flat r rn big (sm (Nat.le_of_lt_succ h))
  exact (c.no_loss thin r out (Submodule.eq_of_le_of_finrank_le inf_le_left
    (c.sizes.2.trans (low.trans le)))).elim

end Chart

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Chart.lift_read

