module

public import SpanningWords

@[expose] public section

/-! A row orthogonal to the distinguished column cannot also kill
all lifts at the normalizing row. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable {a η} {S : Set (V K)} {F : Factor a η}
namespace Incidence
variable (B : Incidence a η S F)

abbrev A := coordinateHyperplane (F.D B.r)
abbrev Readings := B.W →ₗ[K] V K

theorem a_dim : finrank K B.A = 3 := by
  have hn : F.D B.r ≠ 0 := fun e => B.rn (F.inv (e.trans (map_zero _).symm))
  have dim : finrank K B.A + 1 = 4 := hyper_dim _ hn
  omega

def origin : B.P →ₗ[K] B.A →ₗ[K] B.Readings where
  toFun f := (B.panel f.val B.r).domRestrict B.A
  map_add' := by
    intro f g
    simp only [Submodule.coe_add,map_add,LinearMap.add_apply]
    rfl
  map_smul' := by
    intro c f
    simp only [Submodule.coe_smul,map_smul,LinearMap.smul_apply,RingHom.id_apply]
    rfl

theorem origin_free [Infinite K] (G : Window a η S 4) (one : finrank K (fullZ a η) = 1)
    (s : B.A) (kill : ∀ f, B.origin f s = 0) : s = 0 := by
  by_contra hn
  let T := (block a η).flip B.r
  let H := (B0 a η).comap (LinearMap.mulLeft K (words a η B.r)) ⊓
    ((vecMulBilin K K s.val).comp T).ker
  have sub (f : V K) (hf : f ∈ B.T) : atZ a η f ≤ H := by
    intro w hw
    refine ⟨(atZ_iff a η f w).mp hw _ (B.at_r _ (B.inP hf)),?_⟩
    rw [← B.span_at G one f hf] at hw
    obtain ⟨z,hz,_,⟨k,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
    change s.val ᵥ* T (z+B.lift f k) = 0
    rw [map_add,vecMul_add]
    have e : s.val ᵥ* T (B.lift f k) = 0 := DFunLike.congr_fun (kill ⟨f,B.inP hf⟩) k
    rw [e,add_zero]
    change s.val ᵥ* realize a η ⟨z,hz⟩ B.r = 0
    rw [F.eq,vecMul_vecMulVec,dotProduct_comm,
      show F.D B.r ⬝ᵥ s.val = 0 from s.property,zero_smul]
  have low := B.ten G one H sub
  have read (z : H) : a.toCoefficients.beta (T z.val) = words a η B.r * z.val := by
    have m : words a η B.r * z.val ∈ B0 a η := z.property.1
    obtain ⟨X,_,hx⟩ := m
    change a.toCoefficients.beta (a.toCoefficients.beta.leftInverse (words a η B.r * z.val)) = _
    rw [← hx,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective)]
  have inj : Function.Injective (T.domRestrict H) := by
    intro z w e
    apply Subtype.ext
    funext i
    have id : words a η B.r * z.val = words a η B.r * w.val :=
      (read z).symm.trans ((congrArg a.toCoefficients.beta e).trans (read w))
    exact mul_left_cancel₀ (B.unit i) (congrFun id i)
  have mem (z : H) : T z.val ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
    have m : words a η B.r * z.val ∈ B0 a η := z.property.1
    obtain ⟨X,hX,hx⟩ := m
    rwa [← a.beta_injective (hx.trans (read z).symm)]
  have high := block_cap (Z:=↥H) η G.prep.hη (T.domRestrict H) inj mem s.val
    (fun e => hn (Subtype.ext e)) (fun z => z.property.2)
  exact (by decide : ¬ (10:ℕ) ≤ 9) (low.trans high)

end Incidence
end
end Moving39
