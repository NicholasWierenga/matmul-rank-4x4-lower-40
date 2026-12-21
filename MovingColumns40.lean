module

public import CommonImage40

@[expose] public section

/-! The only possible correction has zero image in an injective pencil, so the unprojected columns lie in the fixed space. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section DefectRatio
variable {D : Submodule K (Maps K)}

namespace MovingRow
variable [IsAlgClosed K] (A : MovingRow a η S v D r)
include A

theorem corrected (z : Y a η S r) (b : V K)
    (hg : g ∈ atRow S r) (hz : z.val ∈ atZ a η g) :
    evaluate b (formula a η S r z) ∈ D := by
  let F := evaluate b (formula a η S r z)
  obtain ⟨x,hx⟩ := (simple_iff D (A.setup.jump.window.center _ hg.1).1 F).mpr
    (A.prefixBlock z b hg hz)
  have lift : F - tensor g x ∈ D := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change D.mkQ (F - tensor g x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hx.symm
  obtain ⟨f,hf,diff⟩ := A.other hg
  have fr := (dotProduct_comm f r).trans (show r ⬝ᵥ f = 0 from hf.2)
  have gr := (dotProduct_comm g r).trans (show r ⬝ᵥ g = 0 from hg.2)
  obtain ⟨p,q,_,fp,fq,gp,gq,live,pr,inj⟩ := A.setup.basis hf.1 hg.1 diff A.rn fr gr
  have fin := A.reaches z b hf hg diff fp fq gp gq live pr
  let P := rowRead D p
  let Q := rowRead D q
  have qi : Function.Injective Q := by
    have h := inj 0 1 (Or.inr one_ne_zero)
    rw [zero_smul,zero_add,one_smul] at h
    exact h
  have pi (c : K) : Function.Injective (P - c • Q) := by
    have h := inj 1 (-c) (Or.inl one_ne_zero)
    rw [one_smul,neg_smul,← sub_eq_add_neg] at h
    unfold P Q
    rw [← map_smul,← map_sub]
    exact h
  have xn : x = 0 := by
    apply no_common_generic (K:=K) (X:=D) (Y:=V K) P Q qi pi x
    apply (fin.insert 0).subset
    intro t ht
    by_cases tn : t = 0
    · exact Or.inl tn
    right
    intro h
    have gn : g ⬝ᵥ (p+t • q) ≠ 0 := by
      rw [dotProduct_add,dotProduct_smul,gp,zero_add,smul_eq_mul]
      exact mul_ne_zero tn gq
    apply ht
    unfold P Q
    rw [← map_smul,← map_add]
    let R := (rowRead D (p+t • q)).range
    have inside : F (p+t • q) - (g ⬝ᵥ (p+t • q)) • x ∈ R := ⟨⟨_,lift⟩,rfl⟩
    exact (Submodule.smul_mem_iff R gn).mp
      (by rw [← sub_sub_cancel (F (p+t • q)) ((g ⬝ᵥ (p+t • q)) • x)]
          exact R.sub_mem h inside)
  have zero : tensor g x = 0 := by
    apply LinearMap.ext
    intro u
    change (g ⬝ᵥ u) • x = 0
    rw [xn,smul_zero]
  rw [zero,sub_zero] at lift
  exact lift

theorem inside : (formula a η S r).range ≤ tables η D := by
  rintro _ ⟨z,rfl⟩
  refine ⟨fun b => ?_,LinearMap.ext (fun u => base_zero (A.law z u).2)⟩
  let T := ((evaluate b).comp (formula a η S r)).comp (Y a η S r).subtype.leftInverse
  have sub : Y a η S r ≤ D.comap T := by
    apply iSup_le
    intro g x hx
    have mem : x ∈ Y a η S r := fibre_in _ _ g.property hx
    change T x ∈ D
    have eq : (Y a η S r).subtype.leftInverse x = ⟨x,mem⟩ :=
      LinearMap.leftInverse_apply_of_inj
        (LinearMap.ker_eq_bot.mpr (Y a η S r).subtype_injective) ⟨x,mem⟩
    unfold T
    rw [LinearMap.comp_apply,eq]
    rw [global_fibre] at hx
    exact A.corrected _ b g.property hx
  have hz : T ((Y a η S r).subtype z) ∈ D := sub z.property
  unfold T at hz
  rw [LinearMap.comp_apply,LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (Y a η S r).subtype_injective)] at hz
  exact hz

end MovingRow

end
end Length39.Four
