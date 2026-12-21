module

public import AllRows40

@[expose] public section

/-! Every rank-drop hyperplane supports a linear lift of one defect direction, with simultaneous corrections of all columns. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section Length39.Section.System DefectRatio
variable {D : Submodule K (Maps K)}

structure Planar (a : Square K I) (η f r : V K) where
  q : QuotB a η
  qn : q ≠ 0
  σ : V K →ₗ[K] (I → K)
  rn : r ≠ 0
  fr : f ⬝ᵥ r = 0
  drop : 2 ≤ finrank K (rowQ a η f ⟨r,fr⟩).ker
  law : ∀ x ∈ coordinateHyperplane r, globalDefect a η (σ x) = tensor x q

namespace FixedJump
variable [IsAlgClosed K] (A : FixedJump a η S v D)
include A

theorem plane_lift (hf : f ∈ S) : ∃ r, ∃ P : Planar a η f r, P.q ∈ valueAt a η v f := by
  obtain ⟨w,wn,drop⟩ := evaluation_drop A.rect A.jump.window A.fields.base.data.size le_rfl hf
    ((A.fields.base.upper _ hf).trans (by decide))
  have rn : w.val ≠ 0 := fun e => wn (Subtype.ext e)
  have pos : 1 ≤ finrank K (valueAt a η v f) := (A.jump.band.values_dim _ hf).ge
  obtain ⟨q,hq,qn⟩ := (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp pos)
  let Q := globalDefect a η
  obtain ⟨L,hL⟩ := partial_inverse Q
  let σ := L.comp (tensor.flip q)
  have hits (g : V K) (hg : g ∈ atRow S w.val) : tensor g q ∈ Q.range := by
    have mem := (A.same_plane hf w.property rn drop hg).le hq
    obtain ⟨z,hz,eq⟩ := mem
    change Q z v = q at eq
    rw [← eq]
    refine ⟨(g ⬝ᵥ v) • z,?_⟩
    apply LinearMap.ext
    intro u
    change Q ((g ⬝ᵥ v) • z) u = (g ⬝ᵥ u) • Q z v
    rw [map_smul,LinearMap.smul_apply,fibre_value Q g z hz v (A.jump.good _ hg.1) u,
      smul_smul,mul_div_cancel₀ _ (A.jump.good _ hg.1)]
  refine ⟨w.val,⟨q,qn,σ,rn,w.property,drop,?_⟩,hq⟩
  intro x hx
  apply hL
  obtain ⟨t,tn,ht⟩ := A.jump.window.line.line f hf x
  have h : tensor (f+t • x) q ∈ Q.range :=
    hits _ ⟨ht,(coordinateHyperplane w.val).add_mem ((dotProduct_comm w.val f).trans (show f ⬝ᵥ w.val = 0 from w.property))
      ((coordinateHyperplane w.val).smul_mem t hx)⟩
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at h
  exact (Submodule.smul_mem_iff Q.range tn).mp ((Submodule.add_mem_iff_right Q.range
    (hits _ ⟨hf,(dotProduct_comm w.val f).trans (show f ⬝ᵥ w.val = 0 from w.property)⟩)).mp h)

theorem select_plane (hf : f ∈ S) (hg : g ∈ S)
    (diff : valueAt a η v f ≠ valueAt a η v g) (P : Planar a η f r)
    (b : V K) :
    ∃ x : V K, ∀ p ∈ coordinateHyperplane r, column a η (P.σ p) b - tensor p x ∈ D := by
  let F := (High39.Last.columns a η).flip b |>.comp P.σ
  have choose (p : V K) (hp : p ∈ atRow S r) : ∃ x, F p - tensor p x ∈ D := by
    have mem : P.σ p ∈ atZ a η p := by
      rw [← global_fibre]
      intro u hu
      rw [P.law p hp.2]
      change (p ⬝ᵥ u) • P.q = 0
      rw [hu,zero_smul]
    have inc : restrict p (F p) ∈ D.map (restrict p) :=
      (A.fields.fixed _ hp.1).ge (projected_in mem b)
    obtain ⟨x,hx⟩ := (simple_iff D (A.jump.window.center _ hp.1).1 _).mpr inc
    refine ⟨x,(Submodule.Quotient.mk_eq_zero _).mp ?_⟩
    change D.mkQ (F p - tensor p x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hx.symm
  have fr : f ∈ coordinateHyperplane r := (dotProduct_comm _ _).trans P.fr
  obtain ⟨x,hx⟩ := choose _ ⟨hf,fr⟩
  let Z := F - tensor.flip x
  have common (p : V K) (hp : p ∈ atRow S r) : Z p ∈ D := by
    by_cases dep : p ∈ Submodule.span K {f}
    · obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp dep
      rw [map_smul]
      exact D.smul_mem _ hx
    obtain ⟨u,un,fu,gu,pu⟩ := perpendicular_three f g p
    obtain ⟨s,sp,sf⟩ := unit_separate p f dep
    obtain ⟨c,cn,hc⟩ := A.jump.window.line.line f hf p
    obtain ⟨y,hy⟩ := choose p hp
    obtain ⟨z,hz⟩ := choose _ ⟨hc,(coordinateHyperplane r).add_mem fr
      ((coordinateHyperplane r).smul_mem c hp.2)⟩
    have inj : Function.Injective (pair D u u) :=
      fun _ _ e => A.all_rows hf hg diff fu gu un (congrArg Prod.fst e)
    have eq := compatible F (A.jump.window.center _ hf).1 fu fu pu pu inj
      ((dotProduct_comm _ _).trans sf) (show p ⬝ᵥ s ≠ 0 from by rw [dotProduct_comm,sp];exact one_ne_zero) cn hx hy hz
    rw [eq] at hy
    exact hy
  refine ⟨x,?_⟩
  intro p hp
  obtain ⟨t,tn,ht⟩ := A.jump.window.line.line f hf p
  have h := common _ ⟨ht,(coordinateHyperplane r).add_mem fr ((coordinateHyperplane r).smul_mem t hp)⟩
  rw [map_add,map_smul] at h
  exact (Submodule.smul_mem_iff D tn).mp ((Submodule.add_mem_iff_right D
    (show Z f ∈ D from hx)).mp h)

end FixedJump

end
end Length39.Four
