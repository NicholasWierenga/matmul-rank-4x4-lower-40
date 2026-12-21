module

public import LocalFactor
public import NoBlock

@[expose] public section

/-! Each projected pencil induces the same isomorphism from the
three lifted defect coordinates to the row hyperplane, up to scale. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable {a η} {S : Set (V K)} {F : Factor a η}
namespace Incidence
variable (B : Incidence a η S F)


theorem origin_small [IsAlgClosed K] (G : Window a η S 4) (hr : Fintype.card I = 38)
    (f : B.P) : finrank K (B.origin f).range ≤ 1 := by
  obtain ⟨h,hh⟩ := B.live
  let g : B.P := ⟨h,B.inP hh⟩
  obtain ⟨c,hc⟩ := ((finite_drop (B.origin f) (B.origin g)).union
    (B.line _ hh (-f.val) (B.P.neg_mem f.property))).exists_notMem
  let x := g-c • f
  have tx : x.val ∈ B.T := by
    by_contra no
    apply hc
    right
    change h+c • (-f.val) ∉ B.T
    rw [smul_neg,← sub_eq_add_neg]
    exact no
  have low : finrank K (B.origin f).range ≤ finrank K (B.origin x).range := by
    unfold x
    rw [map_sub,map_smul]
    exact le_of_not_gt (fun e => hc (Or.inl e))
  obtain ⟨L,li,_,le⟩ := B.local_row G hr x.val tx
  have sub : (B.origin x).range ≤ Submodule.span K {L} := by
    rintro _ ⟨s,rfl⟩
    exact le _ (B.at_r x.val x.property) _ ((dotProduct_comm s.val _).trans s.property)
  have ln : L ≠ 0 := by
    let _ : Nontrivial B.W := Module.nontrivial_of_finrank_pos
      (by rw [B.dim];decide : 0 < finrank K B.W)
    obtain ⟨k,kn⟩ := exists_ne (0 : B.W)
    exact fun e => kn (li (by rw [e];rfl))
  exact low.trans ((Submodule.finrank_mono sub).trans_eq (finrank_span_singleton ln))

theorem fixed_row [IsAlgClosed K] (G : Window a η S 4) (hr : Fintype.card I = 38)
    (one : finrank K (fullZ a η) = 1) :
    ∃ L : B.Readings, Function.Injective L ∧
      ∀ f ∈ B.T, ∀ u : V K, f ⬝ᵥ u = 0 → ∀ s : V K, s ⬝ᵥ F.D u = 0 →
        B.panel f u s ∈ Submodule.span K {L} := by
  let _ : AddCommGroup B.Readings := LinearMap.addCommGroup
  obtain ⟨H,dh,sub⟩ := rank_one_image (A:=↥B.A) (B:=B.Readings) B.origin
    (by rw [B.a_dim];decide) (B.origin_small G hr) (B.origin_free G one)
  have source (f : V K) (hf : f ∈ B.T) (L : B.Readings)
      (w : ∃ s : V K, s ⬝ᵥ F.D B.r = 0 ∧ B.panel f B.r s = L) : L ∈ H := by
    obtain ⟨s,hs,rfl⟩ := w
    exact sub ⟨f,B.inP hf⟩ ⟨⟨s,(dotProduct_comm _ s).trans hs⟩,rfl⟩
  obtain ⟨f,hf⟩ := B.live
  obtain ⟨L,li,w,_⟩ := B.local_row G hr f hf
  have ln : L ≠ 0 := by
    let _ : Nontrivial B.W := Module.nontrivial_of_finrank_pos
      (by rw [B.dim];decide : 0 < finrank K B.W)
    obtain ⟨k,kn⟩ := exists_ne (0 : B.W)
    exact fun e => kn (li (by rw [e];rfl))
  have eq : Submodule.span K {L} = H := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (source _ hf _ w))
    (by rw [dh,finrank_span_singleton ln])
  refine ⟨L,li,?_⟩
  intro g hg u hu s hs
  obtain ⟨M,_,r,all⟩ := B.local_row G hr g hg
  rw [eq]
  exact ((Submodule.span_singleton_le_iff_mem _ _).mpr (source _ hg _ r)) (all u hu s hs)

end Incidence
end
end Moving39

#print axioms Moving39.Incidence.fixed_row
