module

public import VariableFour40
public import QuietTwo40

@[expose] public section

namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


/-! Removing one common kernel direction gives a four-dimensional
fiber without changing the generated values. -/
section
variable {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  {Q : X →ₗ[K] V K →ₗ[K] Y} {x : X} {H : Submodule K X}

structure Cut (Q : X →ₗ[K] V K →ₗ[K] Y) (x : X) (H : Submodule K X) : Prop where
  mem : x ∈ Q.ker
  out : x ∉ H
  top : H ⊔ Submodule.span K {x} = ⊤

omit [FiniteDimensional K Y] in
theorem choose_cut (pos : 1 ≤ finrank K Q.ker) : ∃ x H, Cut Q x H := by
  obtain ⟨x,hx,xn⟩ := Q.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp pos)
  obtain ⟨H,hH⟩ := (Submodule.span K {x}).exists_isCompl
  have out : x ∉ H := by
    intro hm
    have h : x ∈ Submodule.span K {x} ⊓ H := ⟨Submodule.mem_span_singleton_self _,hm⟩
    rw [hH.inf_eq_bot] at h
    exact xn h
  exact ⟨x,H,hx,out,hH.symm.sup_eq_top⟩

namespace Cut
variable (D : Cut Q x H)
include D

omit [FiniteDimensional K Y] in
theorem size (U : Submodule K X) (hx : x ∈ U) :
    finrank K (U.comap H.subtype) + 1 = finrank K U := by
  have out : x ∉ (U ⊓ H : Submodule K X) := fun h => D.out h.2
  have eq : (U ⊓ H) ⊔ Submodule.span K {x} = U := by
    apply le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hx))
    intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (D.top.ge (Submodule.mem_top (x:=y)))
    have u : b ∈ U := (Submodule.span_singleton_le_iff_mem _ _).mpr hx hb
    exact Submodule.mem_sup.mpr ⟨a,⟨(U.add_mem_iff_left u).mp hy,ha⟩,b,hb,rfl⟩
  rw [← Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype,inf_comm H U,
    ← Submodule.finrank_sup_span_singleton out,eq]

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem split (z : X) (hz : z ∈ fibre Q f) :
    ∃ w ∈ fibre (Q.domRestrict H) f, Q w.val = Q z := by
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (D.top.ge (Submodule.mem_top (x:=z)))
  have b0 := (Submodule.span_singleton_le_iff_mem _ _).mpr D.mem hb
  have qa : Q a = Q z := by rw [← e,map_add,LinearMap.mem_ker.mp b0,add_zero]
  exact ⟨⟨a,ha⟩,fun u hu => (DFunLike.congr_fun qa u).trans (hz _ hu),qa⟩

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem span : valueSpan (Q.domRestrict H) v S = valueSpan Q v S := by
  apply le_antisymm
  · apply values_le
    intro f hf
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨w.val,fibre_in Q f hf hw,rfl⟩
  apply values_le
  intro f hf
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨w,hw,eq⟩ := D.split z hz
  exact ⟨w,fibre_in _ f hf hw,DFunLike.congr_fun eq v⟩

omit [FiniteDimensional K Y] in
theorem small (ne : S.Nonempty) :
    finrank K (generated (Q.domRestrict H) S) + 1 ≤ finrank K (generated Q S) := by
  have sub : generated (Q.domRestrict H) S ≤ (generated Q S).comap H.subtype := by
    apply iSup_le
    intro f w hw
    exact fibre_in Q f.val f.property (show w.val ∈ fibre Q f.val from hw)
  obtain ⟨f,hf⟩ := ne
  have mem := fibre_in Q f hf (defect_core Q f D.mem)
  exact (Nat.add_le_add_right (Submodule.finrank_mono sub) 1).trans_eq (D.size _ mem)

omit [FiniteDimensional K Y] in
theorem band (op : OpenLine K S) (good : ∀ f ∈ S, f ⬝ᵥ v ≠ 0)
    (dim : ∀ f ∈ S, finrank K (fibre Q f) = 5) (core : finrank K Q.ker ≤ 3) :
    FourBand (Q.domRestrict H) v S := by
  refine ⟨fun f hf g _ => op f hf g,good,?_,?_⟩
  · intro f hf
    have e := D.size _ (defect_core Q f D.mem)
    rw [dim f hf] at e
    change finrank K ((fibre Q f).comap H.subtype) = 4
    omega
  have e := D.size _ D.mem
  change finrank K (Q.ker.comap H.subtype) ≤ 2
  omega

end Cut
end

end
end Length39.FiveVar
#print axioms Length39.FiveVar.Cut.band

