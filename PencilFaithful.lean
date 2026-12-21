module

public import SymmetricLimit

@[expose] public section

/-! If the second conductor has dimension at most seven,
a vanishing projected first family would force too small a
product code. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable {R : Test K}

theorem product_fifteen (fr : Frame a η J R) (hr : Fintype.card I = 38)
    (hz : finrank K (Z3 a η J) ≤ 7) :
    15 ≤ finrank K (M3 a η J * B0 a η) := by
  let N := coordinateOrthogonal (M3 a η J * B0 a η)
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J fr.hη (rows_inj _ _ fr.hR))]
    simp [P3]
  have inc : B0 a η ≤ coordinateOrthogonal (M3 a η J * N) := by
    apply (le_coordinateOrthogonal_mul_iff _ _ _).mpr
    unfold N
    rw [coordinateOrthogonal_involutive]
  have sharp := two_conductor_dimension_sum_bound _ _ _ fr.h1 hm inc
  have le := Submodule.finrank_mono (conductor_le_of_one_mem N _ fr.h1)
  have hn : finrank K N = 38 - finrank K (M3 a η J * B0 a η) := by
    unfold N;rw [finrank_coordinateOrthogonal,hr]
  have hb : finrank K (B0 a η) = 12 := by
    rw [B0,a.finrank_betaInto,Fintype.card_fin,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim η fr.hη)]
  rw [hb,hr] at sharp
  unfold Z3 at hz
  omega

theorem extra_orth_all (d : D3 a η J) (zero : raw a η J d = 0) :
    sumSpace a η J d ≤ coordinateOrthogonal (M3 a η J * B0 a η) := by
  apply (le_coordinateOrthogonal_mul_iff _ _ _).mpr
  rw [mul_le_iff_le_conductor]
  apply sup_le
  · rintro _ ⟨A,rfl⟩
    apply mem_conductor.mpr
    rintro _ ⟨u,rfl⟩
    have sub : (readV a).ker ≤ coordinateOrthogonal (B0 a η) := by
      intro y hy
      apply Submodule.mem_orthogonalBilin.mpr
      rintro _ ⟨B,_,rfl⟩
      have hz := congrArg (fun X => trace (X*B)) (LinearMap.mem_ker.mp hy)
      change (∑ i, trace (a.V i * B) * y i) = 0
      simpa only [readV,Fintype.linearCombination_apply,Matrix.sum_mul,
        Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,Matrix.zero_mul,trace_zero,mul_comm] using hz
    exact sub (LinearMap.mem_ker.mpr (by rw [extra_read,zero,LinearMap.zero_apply,Matrix.mul_zero]))
  · intro z hz
    rw [mem_conductor]
    intro m hm
    exact g_orth a η J (Submodule.mul_mem_mul hm hz)

theorem fiber_four (d : D3 a η J) (zero : raw a η J d = 0) (right : J * R = 1) :
    finrank K (projectedFiber a η J d) ≤ 4 := by
  let g := mulLeftLinearMap (Fin 4) K J
  have sur : Function.Surjective g := by
    intro C
    refine ⟨R*C,?_⟩
    change J * (R*C) = C
    rw [← Matrix.mul_assoc,right,Matrix.one_mul]
  have h := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,
    show finrank K (Matrix (Fin 4) (Fin 4) K) = 16 by simp [Module.finrank_matrix],
    show finrank K (Matrix (Fin 3) (Fin 4) K) = 12 by simp [Module.finrank_matrix]] at h
  have sub : projectedFiber a η J d ≤ g.ker := by
    rw [projectedFiber,zero,LinearMap.range_zero]
    exact fun _ hx => hx
  exact (Submodule.finrank_mono sub).trans (by omega)

theorem pencil_faithful [Infinite K] (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (hz : finrank K (Z3 a η J) ≤ 7) :
    Function.Injective (pencil a η J) := by
  intro d₁ d₂ he
  apply sub_eq_zero.mp
  let d := d₁ - d₂
  have e : pencil a η J d = 0 := by rw [show d = d₁-d₂ from rfl,map_sub,he,sub_self]
  change d = 0
  have zero : raw a η J d = 0 := by
    apply LinearMap.ext
    intro v
    apply rowLinearEquiv.injective
    rw [LinearMap.zero_apply,map_zero]
    exact DFunLike.congr_fun e v
  by_contra hd
  obtain ⟨v,vn⟩ := exists_ne (0 : P3 K)
  have hdim := extra_dim38 a η J d R f rd hr hd v vn (by rw [zero,LinearMap.zero_apply])
  have hs := Submodule.finrank_mono (extra_orth_all d zero)
  rw [finrank_coordinateOrthogonal,hr] at hs
  have hi := (Submodule.finrank_mono (intersection_bound a η J d rd.core.hη)).trans
    ((Submodule.finrank_map_le a.toCoefficients.gamma _).trans (fiber_four d zero rd.core.hR))
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (extraTest a η J d).range
    a.toCoefficients.gamma.range
  rw [a.finrank_range_gamma,Fintype.card_fin,hdim] at eq
  have lo := product_fifteen rd.core hr hz
  unfold sumSpace at hs
  omega

end
end High39
