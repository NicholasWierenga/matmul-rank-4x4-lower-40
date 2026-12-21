module

public import TriTest344

@[expose] public section

/-! The three-by-four regular pencil has a single shift chain. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {U Y : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

structure Triple (K U : Type*) [Field K] [AddCommGroup U] [Module K U] where
  p : U
  q : U
  r : U
  span : ∀ v, ∃ x y z : K, v = x • p + y • q + z • r

theorem three_chain [IsAlgClosed K] (L R : U →ₗ[K] Y)
    (du : finrank K U = 3) (dy : finrank K Y = 4)
    (li : Function.Injective L) (nz : ∀ v : U, v ≠ 0 → ∀ c : K, R v ≠ c • L v) :
    ∃ t : Triple K U, L t.q = R t.p ∧ L t.r = R t.q := by
  let T := L.leftInverse.comp R
  let Q := L.range.mkQ.comp R
  let W := Q.prod (Q.comp T)
  have dim : finrank K (Y ⧸ L.range) = 1 := by
    rw [Submodule.finrank_quotient,LinearMap.finrank_range_of_inj li,dy,du]
  obtain ⟨p,hp,pn⟩ := W.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt
    (show finrank K ((Y ⧸ L.range) × (Y ⧸ L.range)) < finrank K U by
      rw [Module.finrank_prod,dim,du];decide))
  have eq (v : U) (hv : v ∈ Q.ker) : L (T v) = R v := by
    have mem : R v ∈ L.range :=
      (Submodule.Quotient.mk_eq_zero _).mp (show L.range.mkQ (R v) = 0 from hv)
    obtain ⟨y,hy⟩ := mem
    change L (L.leftInverse (R v)) = R v
    rw [← hy,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr li)]
  have hp' : p ∈ Q.ker := congrArg Prod.fst (LinearMap.mem_ker.mp hp)
  have hq' : T p ∈ Q.ker := congrArg Prod.snd (LinearMap.mem_ker.mp hp)
  let P := Submodule.span K {p}
  have qn : T p ∉ P := by
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    exact nz p pn c (by rw [← eq p hp',← hc,map_smul])
  let F := P ⊔ Submodule.span K {T p}
  have sub : F ≤ Q.ker :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hp')
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hq')
  have rn : T (T p) ∉ F := by
    intro h
    have stable : F ≤ F.comap T := by
      apply sup_le
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
          (show T p ∈ F from (show Submodule.span K {T p} ≤ F from le_sup_right) (Submodule.mem_span_singleton_self _))
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr h
    let A : End K F := (T.domRestrict F).codRestrict F (fun x => stable x.property)
    let _ : Nontrivial F := Submodule.nontrivial_iff_ne_bot.mpr (F.ne_bot_iff.mpr
      ⟨p,(show Submodule.span K {p} ≤ F from le_sup_left) (Submodule.mem_span_singleton_self _),pn⟩)
    obtain ⟨c,hc⟩ := A.exists_eigenvalue
    obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
    have e : T v.val = c • v.val := congrArg Subtype.val hv.apply_eq_smul
    exact nz _ (fun h' => hv.2 (Subtype.ext h')) c (by rw [← eq _ (sub v.property),e,map_smul])
  have all : F ⊔ Submodule.span K {T (T p)} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton rn,show F = P ⊔ _ from rfl,
      Submodule.finrank_sup_span_singleton qn,show finrank K P = 1 from finrank_span_singleton pn,du]
  refine ⟨⟨p,T p,T (T p),?_⟩,eq p hp',eq _ hq'⟩
  intro v
  obtain ⟨_,h,_,h3,rfl⟩ := Submodule.mem_sup.mp (show v ∈ F ⊔ Submodule.span K {T (T p)}
    from all.ge Submodule.mem_top)
  obtain ⟨_,h1,_,h2,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨x,rfl⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨y,rfl⟩ := Submodule.mem_span_singleton.mp h2
  obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp h3
  exact ⟨x,y,z,rfl⟩

end
end Rect33.Low
#print axioms Rect33.Low.three_chain
