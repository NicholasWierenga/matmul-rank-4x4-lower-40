module

public import Uniform334
public import Cross334

@[expose] public section

/-! Treat the three coordinates as fixed linear maps of the
normalizing column. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (t : Fin 4 → a.PhysicalAtom)
    (f : LastFrame a t) (e : FirstFrame a t)

def frameMap : P K →ₗ[K] S K where
  toFun p := ![e.v 0 ⬝ᵥ p,e.v 1 ⬝ᵥ p,e.v 2 ⬝ᵥ p,0]
  map_add' := by
    intro p q
    funext j
    fin_cases j <;> simp [dotProduct_add]
  map_smul' := by
    intro c p
    funext j
    fin_cases j <;> simp [dotProduct_smul]

theorem frame_eval (j : Fin 3) (x : P K) : frameMap a t e x j.castSucc = e.v j ⬝ᵥ x := by
  fin_cases j <;> rfl

theorem frame_injective : Function.Injective (frameMap a t e) := by
  let L := Fintype.linearCombination K e.v
  have eq (u : P K) (j : Fin 3) :
      firstAt a (t j.castSucc) (L u) = u j * firstAt a (t j.castSucc) (e.v j) := by
    rw [show L u = ∑ i, u i • e.v i from Fintype.linearCombination_apply _ _ _,
      map_sum, Finset.sum_eq_single j]
    · rw [map_smul,smul_eq_mul]
    · intro k _ hk
      rw [map_smul,e.pair j k hk.symm,smul_zero]
    simp
  have inj : Function.Injective L := by
    intro u v h
    funext j
    apply mul_right_cancel₀ (e.regular j)
    rw [← eq,← eq,h]
  have sur : Function.Surjective L := LinearMap.injective_iff_surjective.mp inj
  intro x y he
  funext j
  obtain ⟨u,hu⟩ := sur (Pi.single j 1)
  have hh (k : Fin 3) : e.v k ⬝ᵥ x = e.v k ⬝ᵥ y := by
    rw [← frame_eval,← frame_eval,he]
  have h : L u ⬝ᵥ x = L u ⬝ᵥ y := by
    simp only [L,Fintype.linearCombination_apply,sum_dotProduct,smul_dotProduct,hh]
  rw [hu] at h
  simpa using h

def ray (i : I) : P K →ₗ[K] S K := (frameMap a t e).comp (a.U i).mulVecLin

theorem ray_axis (i : I) (x : P K) : ray a t e i x = axis a t e x i := by
  have q (u : P K) : word a x u i = u ⬝ᵥ (a.U i *ᵥ x) := by
    change trace (a.U i * vecMulVec x u) = _
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  simp only [axis,q]
  rfl

theorem heavy_ray (i : I) (hi : 1 < (a.U i).rank) (x : P K)
    (all : ∀ y, ray a t e i y ∈ Submodule.span K {ray a t e i x}) : False := by
  let G := (a.U i).mulVecLin.range.map (frameMap a t e)
  have sub : G ≤ Submodule.span K {ray a t e i x} := by
    rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    exact all y
  have d := Submodule.finrank_mono sub
  have low : 1 < finrank K G := by
    let R := (a.U i).mulVecLin.range
    have eq : ((frameMap a t e).comp R.subtype).range = G := by
      rw [LinearMap.range_comp,Submodule.range_subtype]
    have hinj : Function.Injective ((frameMap a t e).comp R.subtype) := by
      intro x y h
      exact R.subtype_injective ((frame_injective a t e) h)
    rw [← eq,LinearMap.finrank_range_of_inj hinj]
    exact hi
  by_cases z : ray a t e i x = 0
  · rw [z,Submodule.span_zero_singleton,finrank_bot] at d
    omega
  rw [finrank_span_singleton z] at d
  omega

theorem corner (i : I) :
    ∃ x : P K, x ≠ 0 ∧ ray a t e i x 0 = ray a t e i x 1 ∧ ray a t e i x 2 = 0 := by
  let r (j : Fin 4) := (LinearMap.proj j).comp (ray a t e i)
  let T := (r 0 - r 1).prod (r 2)
  have hn : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [P,Module.finrank_prod])
  obtain ⟨x,h,xn⟩ := T.ker.ne_bot_iff.mp hn
  exact ⟨x,xn,sub_eq_zero.mp (congrArg Prod.fst (LinearMap.mem_ker.mp h)),
    congrArg Prod.snd (LinearMap.mem_ker.mp h)⟩

end
end Rank334

#print axioms Rank334.heavy_ray
