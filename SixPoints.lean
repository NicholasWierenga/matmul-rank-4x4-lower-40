module

public import Direction

@[expose] public section

/-! Select the projection with all the required avoidance properties
and an explicit set of six labels detecting plane quadrics. -/
namespace Projection44
open MMRank Matrix Module
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

omit [Fintype I] in
theorem projects_off_conic (p : I → V K) (J : Chart K) (R : Test K) (hR : J*R=1)
    (e : V K ≃ₗ[K] V K) (b : Fin 4 → I) (hb : ∀ k, e (Pi.single k 1) = p (b k))
    (f : V K) (hf : ∀ i, f i ≠ 0) (hker : J *ᵥ e f = 0)
    (i j : I) (hd : crossDet f (e.symm (p i)) (e.symm (p j)) ≠ 0) :
    detects (fun t => J *ᵥ p t) (insert i (insert j (Set.range b))) := by
  let pull := fun u : P3 K => (dotProductEquiv K (Fin 4)).symm
    ((dotProductBilin K K u).comp (J.mulVecLin.comp e.toLinearMap))
  have he (u : P3 K) (x : V K) : (pull u ⬝ᵥ x) = u ⬝ᵥ (J *ᵥ e x) :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply
      ((dotProductBilin K K u).comp (J.mulVecLin.comp e.toLinearMap))) x
  have hz (u : P3 K) : pull u ⬝ᵥ f = 0 := by rw [he,hker,dotProduct_zero]
  intro a c d t h v
  have diag (k) : pull a k * pull t k = pull c k * pull d k := by
    have hc (u : P3 K) : u ⬝ᵥ (J *ᵥ p (b k)) = pull u k := by
      rw [← hb k,← he,dotProduct_single,mul_one]
    simpa only [hc] using h (b k) (Or.inr (Or.inr (Set.mem_range_self k)))
  have van (l) (hl : l ∈ insert i (insert j (Set.range b))) :
      qDiff (pull a) (pull c) (pull d) (pull t) (e.symm (p l)) = 0 := by
    rw [qDiff,he,he,he,he,LinearEquiv.apply_symm_apply,sub_eq_zero]
    exact h l hl
  have hall := six_quadratic _ _ _ _ _ _ _ hf hd diag (hz a) (hz c) (hz d) (hz t)
    (van i (Or.inl rfl)) (van j (Or.inr (Or.inl rfl))) (e.symm (R *ᵥ v))
  rwa [qDiff,he,he,he,he,LinearEquiv.apply_symm_apply,mulVec_mulVec,hR,
    one_mulVec,sub_eq_zero] at hall

omit [Fintype I] in
theorem avoids (J : Chart K) (f : V K) (hk : J.mulVecLin.ker = Submodule.span K {f})
    (L : Submodule K (V K)) (h : f ∉ L) :
    Function.Injective (J.mulVecLin.domRestrict L) := by
  intro x y he
  have hm : x.val - y.val ∈ J.mulVecLin.ker := LinearMap.mem_ker.mpr
    (by rw [map_sub]; exact sub_eq_zero.mpr he)
  rw [hk,Submodule.mem_span_singleton] at hm
  obtain ⟨c,hc⟩ := hm
  by_cases hz : c = 0
  · rw [hz,zero_smul] at hc
    exact Subtype.ext (sub_eq_zero.mp hc.symm)
  · exfalso
    apply h
    apply (Submodule.smul_mem_iff L hz).mp
    rw [hc]
    exact L.sub_mem x.property y.property

variable (a : Square K I) (η : V K)

theorem choose_projection [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 36) :
    ∃ J : Chart K, ∃ R : Test K, ∃ f : V K, ∃ A : Set I,
      J*R=1 ∧ Generic a η J ∧ strong a J ∧ J *ᵥ f = 0 ∧
      (∀ i, a.W i *ᵥ f ≠ 0) ∧ A.ncard ≤ 6 ∧ detects (evaluatedAt a η J) A := by
  classical
  obtain ⟨e,b,hb⟩ := point_basis a η prep.hη
  obtain ⟨i,j,hij⟩ := choose_witness a η prep.hη prep.hnz (by omega) e
  let T := Sum.elim (Sum.elim (evaluated a η) (groupCore a))
    (fun l => (a.W l).mulVecLin.ker)
  obtain ⟨f,hf,hd,hg⟩ := good_center (fun t => (T t).comap e.toLinearMap) _ _ hij
  have away (t) (h : T t ≠ ⊤) : e f ∉ T t := by
    apply hg t
    intro htop
    apply h
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := e.surjective x
    exact (show y ∈ (T t).comap e.toLinearMap by rw [htop]; trivial)
  have h0 : e f ≠ 0 := by
    intro he
    exact hf 0 (congrFun (e.map_eq_zero_iff.mp he) 0)
  obtain ⟨J,R,hR,hker,_⟩ := chart_of_line (e f) h0
  have hk : J *ᵥ e f = 0 := LinearMap.mem_ker.mp (show e f ∈ J.mulVecLin.ker by
    rw [hker]; exact Submodule.subset_span (Set.mem_singleton _))
  refine ⟨J,R,e f,insert i (insert j (Set.range b)),hR,?_,?_,hk,?_,?_,
    projects_off_conic (pts a η) J R hR e b hb f hf hk i j hd⟩
  · intro G h
    exact avoids J _ hker _ (away (Sum.inl (Sum.inl G)) h)
  · intro G h
    exact avoids J _ hker _ (away (Sum.inl (Sum.inr G)) h)
  · intro l
    apply away (Sum.inr l)
    intro h
    have hz : (a.W l).mulVecLin = 0 := LinearMap.ker_eq_top.mp h
    apply (prep.hn l).2.2
    ext r s
    simpa [mulVecLin_apply] using congrFun (DFunLike.congr_fun hz (Pi.single s 1)) r
  · have hle : (Set.range b).ncard ≤ 4 := by
      rw [← Set.image_univ]
      apply (Set.ncard_image_le (s := Set.univ) (f := b)).trans
      rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]
    have h1 := Set.ncard_insert_le j (Set.range b)
    have h2 := Set.ncard_insert_le i (insert j (Set.range b))
    omega

end
end Projection44
