module

public import PlaneMove

@[expose] public section

/-! Count the possible second tests over a fixed pair of rows. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}

omit [Fintype I] in
theorem image_bound {Z : Type*} [AddCommGroup Z] [Module K Z] (hη : η ≠ 0)
    (T : Z →ₗ[K] M4 K) (inj : Function.Injective T)
    (mem : ∀ z, T z ∈ matricesInto (S := Fin 4) (coordinateHyperplane η))
    (L : Submodule K (V K)) (hz : ∀ z, ∀ s ∈ L, s ᵥ* T z = 0) :
    finrank K Z ≤ (4 - finrank K L) * 3 := by
  let F := coordinateHyperplane η
  have into (z : Z) : (rowLinearEquiv (T z)).range ≤ F := by
    rw [rowLinearEquiv_apply]
    exact (mem_matricesInto F _).mp (mem z)
  have kill (z : Z) : L ≤ (rowLinearEquiv (T z)).ker := by
    rw [rowLinearEquiv_apply]
    exact fun s hs => hz z s hs
  let f := rowLinearEquiv.toLinearMap.comp T
  have hi : Function.Injective f := fun _ _ e => inj (rowLinearEquiv.injective e)
  have cap := finrank_le_annihilator_capacity L F f hi into kill
  have hf : finrank K F = 3 := by
    have ht : finrank K F + 1 = 4 := hyper_dim η hη
    omega
  rwa [show finrank K (V K) = 4 by simp [V],hf] at cap

theorem recover_block {x : V K} {z : I → K} (h : words a η x * z ∈ B0 a η) :
    a.toCoefficients.beta (block a η z x) = words a η x * z ∧
    block a η z x ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
  obtain ⟨B,hB,hb⟩ := h
  have he : block a η z x = B := by
    change a.toCoefficients.beta.leftInverse (words a η x * z) = _
    rw [← hb,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective)]
  rw [he]
  exact ⟨hb,hB⟩

variable {r s : V K}
def OnPair (a : Square K I) (η r s : V K) (T : End K (V K)) : Prop :=
  ∀ z, words a η r * z ∈ B0 a η → words a η s * z ∈ B0 a η →
    ∀ x : V K, T x ᵥ* block a η z r = x ᵥ* block a η z s

theorem action_on_pair [IsAlgClosed K] {h : I → Kˣ} (c : Corner (a.rescale h) η J u)
    {v : P3 K} (ind : Independent u v) :
    OnPair a η (u ᵥ* J) (v ᵥ* J) (c.op v) := by
  intro z hz hw
  apply c.plane_move ind (z:=coordinateScale h z)
  · exact (recover_block hz).1.trans (rescale_product a η h _ _).symm
  · exact (recover_block hw).1.trans (rescale_product a η h _ _).symm

theorem two_recover (prep : Prepared a η) (sn : s ≠ 0)
    (unit : ∀ i, words a η r i ≠ 0) (z : I → K) (hz : words a η r * z ∈ B0 a η)
    (hs : words a η s * z ∈ B0 a η) (zero : block a η z s = 0) : z = 0 := by
  have prod : words a η s * (words a η r * z) = 0 := by
    rw [mul_left_comm,← (recover_block hs).1,zero,map_zero,mul_zero]
  have nz : words a η s ≠ 0 := fun h =>
    sn (words_injective _ _ prep.hη (h.trans (map_zero _).symm))
  have h := (prep.hnz _ (words_mem _ _ s) _ hz prod).resolve_left nz
  funext i
  exact (mul_eq_zero.mp (congrFun h i)).resolve_left (unit i)

end
end Five39
