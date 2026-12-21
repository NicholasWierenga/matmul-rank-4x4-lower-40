module

public import PlaneFill

@[expose] public section

/-! A linear extension of the projected operator fields would
commute with a distinguished pair, an impossibility. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable [IsAlgClosed K]
namespace Anchor
variable (A : Anchor a η r S)
include A

omit [IsAlgClosed K] in
theorem rank (v : V K) (vn : v ≠ 0) : 2 ≤ finrank K (response a η v).range :=
  response_two A.win.prep A.low v vn

theorem big : 3 ≤ finrank K (response a η r).range :=
  response_three A.win.prep A.low A.cap A.rn

theorem no_extension (P : V K →ₗ[K] End K (V K))
    (agrees : ∀ f, Here S r f → ∃ D : Located a η f, D.row = r ∧
      ∀ v, f ⬝ᵥ v = 0 → P v = D.ops v) : False := by
  have commute (u v x : V K) : P u (P v x) = P v (P u x) := by
    apply A.bilinear_fill (fun p q => P p (P q x) = P q (P p x))
    · intro y z w h k
      simp only [map_add,LinearMap.add_apply,h,k]
    · intro y z w h k
      simp only [map_add,LinearMap.add_apply,h,k]
    intro f hf u v hu hv
    obtain ⟨D,_,eq⟩ := agrees _ hf
    rw [eq _ hu,eq _ hv,D.common]
  have sees (u x : V K) : response a η r (P u x) = response a η u x := by
    have step (f : V K) (hf : Here S r f) (v : V K) (hv : f ⬝ᵥ v = 0) :
        response a η r (P v x) = response a η v x := by
      obtain ⟨D,e,eq⟩ := agrees _ hf
      rw [← e,eq _ hv,D.seen _ hv]
    obtain ⟨f,g,v,w,hf,hg,hv,hw,e⟩ := A.split u
    rw [← e,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,step _ hf _ hv,step _ hg _ hw]
  have wide (v : V K) (vn : v ≠ 0) : 2 ≤ finrank K (P v).range := by
    have le : (P v).ker ≤ (response a η v).ker := by
      intro x hx
      rw [LinearMap.mem_ker,← sees,LinearMap.mem_ker.mp hx,map_zero]
    have d := Submodule.finrank_mono le
    have e := (P v).finrank_range_add_finrank_ker
    have h := (response a η v).finrank_range_add_finrank_ker
    have m := A.rank _ vn
    omega
  obtain ⟨f,hf,h⟩ := A.live
  obtain ⟨D,_,eq⟩ := agrees f ⟨hf,h⟩
  obtain ⟨v,w,R,hv,hw,dim,avoid⟩ := D.avoid_pair
  rw [← eq _ hv,← eq _ hw] at avoid
  obtain ⟨χ,ker⟩ := hyper_form R dim
  exact central_small _ _ _ avoid (commute v w) χ ker P (commute v) (commute w) wide

theorem response_line : finrank K (response a η r).ker = 1 := by
  have h := (response a η r).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at h
  have low := A.big
  by_contra! hn
  have inj : Function.Injective (response a η r) :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  obtain ⟨p,hp⟩ := (response a η r).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let P : V K →ₗ[K] End K (V K) :=
    { toFun := fun v => p.comp (response a η v)
      map_add' := by intro v w;rw [map_add,LinearMap.comp_add]
      map_smul' := by intro t v;rw [map_smul,LinearMap.comp_smul];rfl }
  apply A.no_extension P
  intro f hf
  obtain ⟨D,e⟩ := A.locate _ hf.1 hf.2
  refine ⟨D,e,?_⟩
  intro v hv
  apply LinearMap.ext
  intro x
  have eq := D.seen v hv x
  rw [e] at eq
  change p (response a η v x) = _
  rw [← eq]
  exact DFunLike.congr_fun hp _

theorem response3 : finrank K (response a η r).range = 3 := by
  have h := (response a η r).finrank_range_add_finrank_ker
  rw [A.response_line,show finrank K (V K) = 4 by simp [V]] at h
  omega

end Anchor
end
end Five39

#print axioms Five39.Anchor.response3
