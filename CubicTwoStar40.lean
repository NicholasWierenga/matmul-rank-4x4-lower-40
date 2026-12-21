module

public import CubicFinish40

@[expose] public section

/-! A full first conductor of dimension two with product dimension
five is incompatible with two projected second words. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
open High39.Last
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)}

theorem no_two_star [IsAlgClosed K] (A : Data a η S 2) (rect : RectBound K 3 33)
    (d : finrank K (Rank344.D a η) = 2) (e : finrank K (Rank344.E a η) = 5)
    (t : ∀ f ∈ S, 2 ≤ finrank K (projectedMaps a η f))
    (small : finrank K (dualTest a η).ker ≤ 15) : False := by
  obtain ⟨f,hf⟩ := A.win.live
  obtain ⟨_,c,J,R,_,rd,_⟩ := A.win.center _ hf
  have d' : finrank K (Rank344.D (a.rescale c) η) = 2 := (first_dim_scale _ _ c).trans d
  have e' : finrank K (Rank344.E (a.rescale c) η) = 5 := by
    rw [star_scale,LinearEquiv.finrank_map_eq,e]
  have h := model_of_minimal rect rd A.size (Five39.max_rescale a η A.max c) 2 le_rfl d' e'
  rw [phys_scale] at h
  obtain ⟨M⟩ := h
  let event : Pin.Event a η S := ⟨A,rect,d,e,t,M⟩
  obtain ⟨B,g,mon,deg,mul⟩ := event.monic_model
  let P : Pin.Pent a η S g := ⟨B,mon,deg,mul⟩
  obtain ⟨q,hq,qn,kill⟩ := P.generator
  let Q : Pin.Model5 a η S g q := ⟨P,hq,qn,kill⟩
  obtain ⟨C⟩ := Q.exists_split
  exact C.impossible small

end Length39.Small
#print axioms Length39.Small.no_two_star
