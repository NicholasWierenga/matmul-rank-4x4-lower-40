module

public import FullLower
public import ThinRows

@[expose] public section

/-! In a single column direction a plane of full second conductor
rows would meet every second-label kernel. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)


omit [Fintype I] in
theorem plane_inside (W : Submodule K (V K)) (dw : 2 ≤ finrank K W) :
    ∃ H ≤ W, finrank K H = 2 := by
  have hn : W ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨x,hx,xn⟩ := W.ne_bot_iff.mp hn
  have out : ¬W ≤ Submodule.span K {x} := by
    intro h
    have he := Submodule.finrank_mono h
    rw [finrank_span_singleton xn] at he
    omega
  obtain ⟨y,hy,yn⟩ := Set.not_subset.mp out
  refine ⟨Submodule.span K {x} ⊔ Submodule.span K {y},
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hy),?_⟩
  rw [Submodule.finrank_sup_span_singleton yn,finrank_span_singleton xn]

variable {a η}

theorem Factor.equation (F : Factor a η) (z : fullZ a η) (i : I) (u : V K) :
    ((F.row z).val ᵥ* a.V i) ⬝ᵥ F.D u = words a η u i * z.val i := by
  have he := congrFun (beta_realize _ _ z u) i
  change trace (a.V i * realize a η z u) = _ at he
  rw [F.eq,mul_vecMulVec,trace_vecMulVec] at he
  rw [← dotProduct_mulVec,dotProduct_comm]
  exact he

theorem Factor.thin_cap (F : Factor a η) (prep : Prepared a η) (thin : Thin a η) :
    finrank K (fullZ a η) ≤ 1 := by
  by_contra! large
  let T := (coordinateHyperplane η).subtype.comp F.row
  have ti : Function.Injective T := fun _ _ e => F.inj (Subtype.ext e)
  obtain ⟨H,le,dh⟩ := plane_inside T.range (by rw [LinearMap.finrank_range_of_inj ti];exact large)
  have sub : T.range ≤ coordinateHyperplane η := by
    rintro _ ⟨z,rfl⟩
    exact (F.row z).property
  obtain ⟨B,hB,hb⟩ := prep.h1
  obtain ⟨r,hr⟩ := hyperplaneInput_surjective η prep.hη ⟨B,hB⟩
  have one : words a η r = 1 := (congrArg a.toCoefficients.alpha
    (congrArg Subtype.val hr)).trans hb
  apply thin H dh (le.trans sub)
  intro i
  let g := ((dotProductBilin K K (F.D r)).comp (a.V i).vecMulLinear).domRestrict H
  have nz : g.ker ≠ ⊥ := by
    intro eq
    have d := g.finrank_range_add_finrank_ker
    rw [eq,finrank_bot,dh] at d
    have cap := g.range.finrank_le
    rw [finrank_self] at cap
    omega
  obtain ⟨s,hs,sn⟩ := g.ker.ne_bot_iff.mp nz
  obtain ⟨z,hz⟩ := le s.property
  have kill : z.val i = 0 := by
    have h := F.equation z i r
    have se : (F.row z).val = s.val := hz
    rw [se,one,Pi.one_apply,one_mul,dotProduct_comm] at h
    exact h.symm.trans (LinearMap.mem_ker.mp hs)
  apply Submodule.ne_bot_iff _ |>.mpr
  refine ⟨s.val,⟨s.property,?_⟩,fun h => sn (Subtype.ext h)⟩
  change s.val ᵥ* a.V i = 0
  funext j
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp F.inv (Pi.single j 1)
  have e := F.equation z i u
  rw [show (F.row z).val = s.val from hz,hu,dotProduct_single,mul_one,kill,mul_zero] at e
  exact e

theorem Window.one [IsAlgClosed K] {S : Set (V K)} {n : ℕ}
    (G : Window a η S n) (hr : Fintype.card I = 38) (hn : n = 4)
    (thin : Thin a η) : finrank K (fullZ a η) = 1 := by
  obtain ⟨F⟩ := G.fixed_factor hr hn
  exact le_antisymm (F.thin_cap G.prep thin) (Submodule.one_le_finrank_iff.mpr (G.positive hr))

end
end Moving39

#print axioms Moving39.Window.one
