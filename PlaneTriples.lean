module

public import OpenRank

@[expose] public section

/-! For three distinct planes spanning four dimensions there is
a hyperplane meeting their three lines independently. -/
namespace Moving39
open Module MMRank Matrix Projection44 Square39
noncomputable section
variable {K : Type*} [Field K]
variable (A B C : Submodule K (V K))


def addRows : (↥A × ↥B) →ₗ[K] V K :=
  A.subtype.comp (LinearMap.fst K A B) + B.subtype.comp (LinearMap.snd K A B)

abbrev Relations := C.comap (addRows A B)

theorem relation_dim (da : finrank K A = 2) (db : finrank K B = 2)
    (dc : finrank K C = 2) (full : (A ⊔ B) ⊔ C = ⊤) :
    finrank K (Relations A B C) = 2 := by
  let T := C.mkQ.comp (addRows A B)
  have eq : T.ker = Relations A B C := by
    ext x
    exact Submodule.Quotient.mk_eq_zero _
  have sur : Function.Surjective T := by
    intro q
    obtain ⟨v,rfl⟩ := C.mkQ_surjective q
    have h : v ∈ (A ⊔ B) ⊔ C := by rw [full];trivial
    obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),by rw [map_add C.mkQ,show C.mkQ z = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr hz,add_zero];rfl⟩
  have ht := T.finrank_range_add_finrank_ker
  rw [eq,LinearMap.range_eq_top.mpr sur,finrank_top,Submodule.finrank_quotient,
    show finrank K (V K) = 4 by simp [V],finrank_prod,da,db,dc] at ht
  omega

def probe : V K →ₗ[K] Relations A B C →ₗ[K] (K × K) where
  toFun η := ((dotProductBilin K K η).comp ((A.subtype.comp (LinearMap.fst K A B)).comp
    (Relations A B C).subtype)).prod
    ((dotProductBilin K K η).comp ((B.subtype.comp (LinearMap.snd K A B)).comp
      (Relations A B C).subtype))
  map_add' := by
    intro η θ
    apply LinearMap.ext
    intro d
    exact Prod.ext (add_dotProduct η θ _) (add_dotProduct η θ _)
  map_smul' := by
    intro c η
    apply LinearMap.ext
    intro d
    exact Prod.ext (smul_dotProduct c η _) (smul_dotProduct c η _)

theorem probe_free (d : Relations A B C) (zero : ∀ η, probe A B C η d = 0) : d = 0 := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext i
    have eq : Pi.single i (1 : K) ⬝ᵥ d.val.1.val = 0 :=
      congrArg Prod.fst (zero (Pi.single i 1))
    simpa using eq
  · apply Subtype.ext
    funext i
    have eq : Pi.single i (1 : K) ⬝ᵥ d.val.2.val = 0 :=
      congrArg Prod.snd (zero (Pi.single i 1))
    simpa using eq

end
end Moving39
