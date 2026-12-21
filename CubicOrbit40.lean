module

public import CubicScore40

@[expose] public section

/-! Full first maps restrict into all projected first spaces.
Consequently every projected column map is a symmetrizer of
the same moment model. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}


structure Event (a : Square K I) (η : V K) (S : Set (V K)) where
  base : Data a η S 2
  rect : RectBound K 3 33
  d : finrank K (Rank344.D a η) = 2
  e : finrank K (Rank344.E a η) = 5
  two : ∀ f ∈ S, 2 ≤ finrank K (projectedMaps a η f)
  model : PolynomialModel (Rank344.Phys a η) 2

namespace Event
variable [IsAlgClosed K] (A : Event a η S)
include A

abbrev U := A.model.L.ker ⊓ H K 7

abbrev Y := (H K 7).map A.model.L

abbrev cubics := (H K 3).subtype.comp A.model.P.toLinearMap

abbrev chart (f : V K) := A.cubics.domRestrict (coordinateHyperplane f)

omit [IsAlgClosed K] in
theorem chart_mem (f : V K) (x : coordinateHyperplane f) : A.chart f x ∈ H K 3 :=
  (A.model.P x.val).property

omit [IsAlgClosed K] in
theorem row (C : M4 K) (hc : C ∈ Rank344.Phys a η) (x : V K) : x ᵥ* C ∈ A.Y := by
  obtain ⟨p,e⟩ := A.model.C.surjective ⟨C,hc⟩
  rw [← show (A.model.C p).val = C from congrArg Subtype.val e,A.model.read]
  exact Submodule.mem_map_of_mem (Forms.mul (n:=3) (m:=4) (A.model.P x).property p.property)

omit [IsAlgClosed K] in
theorem dimensions : finrank K A.U + finrank K A.Y = 8 := by
  let F := A.model.L.domRestrict (H K 7)
  have eq : A.U = F.ker.map (H K 7).subtype := by
    ext p
    constructor
    · intro h
      exact ⟨⟨p,h.2⟩,h.1,rfl⟩
    rintro ⟨q,hq,rfl⟩
    exact ⟨hq,q.property⟩
  have d := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,Forms.dim] at d
  rw [eq,Submodule.finrank_map_subtype_eq,add_comm]
  exact d

omit [IsAlgClosed K] in
theorem narrow (g : K[X]) (hg : g ∈ H K 3) (gn : g ≠ 0)
    (W : Submodule K K[X]) (sub : W ≤ A.U) (inc : W ≤ piece g 4) : finrank K W ≤ 3 := by
  let p : ↥(degreeLT K 4) := ⟨g,hg⟩
  let u := A.model.P.symm p
  have un : u ≠ 0 := fun z => gn (congrArg Subtype.val
    (A.model.P.symm.injective (z.trans (map_zero _).symm)))
  let T := (Full.rowEval u).domRestrict (Rank344.Phys a η)
  let F := (times g).domRestrict (H K 4)
  let N := W.comap F
  have lower : finrank K W ≤ finrank K N := by
    have into : W ≤ N.map F := by
      intro w hw
      obtain ⟨q,hq,rfl⟩ := inc hw
      exact ⟨⟨q,hq⟩,hw,rfl⟩
    exact (Submodule.finrank_mono into).trans (Submodule.finrank_map_le _ _)
  have upper : N.map A.model.C.toLinearMap ≤ T.ker := by
    rintro _ ⟨q,hq,rfl⟩
    change u ᵥ* (A.model.C q).val = 0
    rw [A.model.read,show u = A.model.P.symm p from rfl,LinearEquiv.apply_symm_apply]
    exact (sub (show F q ∈ W from hq)).1
  have hi := Submodule.finrank_mono upper
  rw [LinearEquiv.finrank_map_eq] at hi
  exact lower.trans (hi.trans (physical_row_cap A.base.win.prep A.base.size.le u un))

theorem subset {c : I → Kˣ} {B : Chart K} {R : Test K}
    (rd : Ready (a.rescale c) η B R f) (safe : safeAmple (pts (a.rescale c) η) B) :
    Rank344.Phys a η ≤ Projection44.physical (a.rescale c) η B := by
  let b := a.rescale c
  have d : finrank K (Rank344.D b η) = 2 := (first_dim_scale _ _ c).trans A.d
  have e : finrank K (Rank344.E b η) = 5 := by
    unfold b
    rw [star_scale,LinearEquiv.finrank_map_eq,A.e]
  have eq : M3 b η B * Rank344.D b η = Rank344.E b η := Submodule.eq_of_le_of_finrank_le
    (Submodule.mul_le.mpr fun _ hm _ hw => Submodule.mul_mem_mul (M_sub b η B hm) hw)
    ((show finrank K (Rank344.E b η) ≤ finrank K (Rank344.D b η)+3 by omega).trans
      (first_projected A.rect rd A.base.size (Five39.max_rescale a η A.base.max c) safe e.ge d.ge))
  have inc : Rank344.E b η ≤ E3 b η B := by
    rw [← eq]
    exact Submodule.mul_le.mpr fun _ hm _ hw =>
      Submodule.mul_mem_mul hm (full_word_restricted b η B hw)
  rw [← phys_scale a η c]
  exact fun _ h => inc h

theorem fitting (hf : f ∈ S) (D) (hD : D ∈ projectedMaps a η f) :
    Fits (A.chart f) A.model.L D := by
  obtain ⟨fn,c,B,R,_,rd,safe⟩ := A.base.win.center _ hf
  intro u v w hw
  let m : J K 4 := ⟨w,hw⟩
  let C := (A.model.C m).val
  have rep (x : coordinateHyperplane f) : A.model.L (A.chart f x*w) = x.val ᵥ* C :=
    (A.model.read x.val m).symm
  rw [rep,rep]
  have mem : C ∈ Projection44.physical (a.rescale c) η B := A.subset rd safe (A.model.C m).property
  obtain ⟨r,hr⟩ := (chart_image f fn B R rd.core.hR rd.hf).ge u.property
  obtain ⟨s,hs⟩ := (chart_image f fn B R rd.core.hR rd.hf).ge v.property
  unfold projectedMaps High39.Last.physical at hD
  induction hD using Submodule.span_induction with
  | mem x h =>
    obtain ⟨y,hy,p,rfl⟩ := h
    have eq := Projection44.symmetry _ _ _ rd.core.hη C mem
      (changeWords a η f c B R fn rd ⟨y,hy⟩) s r
    rw [block_chart,block_chart] at eq
    change (B.vecMulLinear s ᵥ* C) ᵥ* block a η y (B.vecMulLinear r) =
      (B.vecMulLinear r ᵥ* C) ᵥ* block a η y (B.vecMulLinear s) at eq
    rw [hr,hs] at eq
    change block a η y u.val *ᵥ p ⬝ᵥ (v.val ᵥ* C) =
      block a η y v.val *ᵥ p ⬝ᵥ (u.val ᵥ* C)
    rw [dotProduct_comm, dotProduct_comm _ (u.val ᵥ* C),dotProduct_mulVec,dotProduct_mulVec,eq]
  | zero => simp
  | add x y _ _ hx hy => simp only [LinearMap.add_apply,add_dotProduct,hx,hy]
  | smul c x _ hx => simp only [LinearMap.smul_apply,smul_dotProduct,hx]

end Event

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Event.fitting
