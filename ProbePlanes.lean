module

public import ProbeRank

@[expose] public section

/-! An injective probe precludes a plane in the hyperplane
meeting all three kernel planes nontrivially. -/
namespace Moving39
open Module MMRank Matrix Projection44 Square39
noncomputable section
variable {K : Type*} [Field K]
variable (A B C : Submodule K (V K))

variable (η : V K)

theorem avoids_one (inj : Function.Injective (probe A B C η))
    (H : Submodule K (V K)) (dh : finrank K H = 2) (sub : H ≤ coordinateHyperplane η)
    (a : H ⊓ A ≠ ⊥) (b : H ⊓ B ≠ ⊥) : H ⊓ C = ⊥ := by
  have no (x y : V K) (hx : x ∈ H ⊓ A) (hy : y ∈ H ⊓ B)
      (hz : x+y ∈ C) : x = 0 ∧ y = 0 := by
    let d : Relations A B C := ⟨(⟨x,hx.2⟩,⟨y,hy.2⟩),hz⟩
    have e : probe A B C η d = 0 := Prod.ext (sub hx.1) (sub hy.1)
    have z : d = 0 := inj (e.trans (map_zero _).symm)
    exact ⟨congrArg (fun r : Relations A B C => r.val.1.val) z,
      congrArg (fun r : Relations A B C => r.val.2.val) z⟩
  obtain ⟨x,hx,xn⟩ := (Submodule.ne_bot_iff _).mp a
  obtain ⟨y,hy,yn⟩ := (Submodule.ne_bot_iff _).mp b
  have out : y ∉ Submodule.span K {x} := by
    intro h
    have hh : y ∈ H ⊓ A := ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) h
    exact yn (no y (-y) hh (Submodule.neg_mem _ hy) (by rw [add_neg_cancel];exact C.zero_mem)).1
  have span : Submodule.span K {x} ⊔ Submodule.span K {y} = H := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx.1)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hy.1)
    rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton xn,dh]
  apply eq_bot_iff.mpr
  rintro z ⟨hz,zc⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (span.ge hz)
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨p,q⟩ := no _ _ (Submodule.smul_mem _ r hx) (Submodule.smul_mem _ s hy) zc
  rw [p,q,add_zero]
  exact Submodule.zero_mem _

theorem injective_open {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] (T : V K →ₗ[K] X →ₗ[K] Y) :
    OpenLine K {η : V K | Function.Injective (T η)} := by
  have eq : {η : V K | Function.Injective (T η)} = {η : V K | finrank K (T η).ker ≤ 0} := by
    ext η
    simp only [Set.mem_ofPred_eq,Nat.le_zero,Submodule.finrank_eq_zero,LinearMap.ker_eq_bot]
  rw [eq]
  exact kernel_open _ _

theorem probe_open : OpenLine K {η : V K | Function.Injective (probe A B C η)} := by
  let _ : AddCommGroup (Relations A B C) :=
    Submodule.addCommGroup (R:=K) (M:=↥A × ↥B) _
  exact injective_open (X:=↥(Relations A B C)) (Y:=K × K) (probe A B C)

end
end Moving39
