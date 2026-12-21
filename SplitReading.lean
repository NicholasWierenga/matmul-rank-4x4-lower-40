module

public import RawBlock
public import PlaneComponents

@[expose] public section

/-! Split the projected sight plane along the full column, leaving
one moving row functional. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable (F : Factor a η) (f r : V K)

structure Reading where
  E : atZ a η f →ₗ[K] coordinateHyperplane η
  L : atZ a η f →ₗ[K] coordinateHyperplane η
  source : ∃ s : V K, s ⬝ᵥ F.D r = 0 ∧ ∀ w : atZ a η f, s ᵥ* block a η w.val r = (L w).val
  eq : ∀ u : V K, f ⬝ᵥ u = 0 → ∀ s : V K, ∃ c : K, ∀ w : atZ a η f,
    s ᵥ* block a η w.val u = (s ⬝ᵥ F.D u) • (E w).val + c • (L w).val

theorem split_reading (fn : f ≠ 0) (rn : r ≠ 0) (orth : f ⬝ᵥ r = 0)
    (nz : fullZ a η ≠ ⊥)
    (c : I → Kˣ) (J : Chart K) (R : Test K) (rd : Ready (a.rescale c) η J R f)
    (narrow : Narrow (a.rescale c) η J) :
    Nonempty (Reading a η F f r) := by
  let A := sight (family (a.rescale c) η J)
  let inc := changeWords a η f c J R fn rd
  obtain ⟨Y,dy,sub⟩ := narrow.plane
  obtain ⟨w,hw,wn⟩ := (fullZ a η).ne_bot_iff.mp nz
  let z : fullZ a η := ⟨w,hw⟩
  let z' : atZ a η f := ⟨w,to_atZ _ _ _ hw⟩
  have gn : (F.row z).val ≠ 0 := fun e =>
    wn (congrArg Subtype.val (F.inj ((Subtype.ext e).trans (map_zero _).symm)))
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ gn
  let φ : Dual K (Output (a.rescale c) η J) := (dotProductBilin K K x).comp
    ((coordinateHyperplane η).subtype.comp (LinearMap.applyₗ (inc z')))
  have eval (u : P3 K) (s : V K) : φ (A u s) = s ⬝ᵥ F.D (u ᵥ* J) := by
    change x ⬝ᵥ (sight (family (a.rescale c) η J) u s (inc z')).val = _
    rw [word_relation]
    change x ⬝ᵥ (s ᵥ* realize a η z (u ᵥ* J)) = _
    rw [F.eq,vecMul_vecMulVec,dotProduct_smul,hx,smul_eq_mul,mul_one]
  have onto (u : V K) (hu : f ⬝ᵥ u = 0) : ∃ v : P3 K, v ᵥ* J = u :=
    (chart_image f fn J R rd.core.hR rd.hf).ge hu
  obtain ⟨v,vr⟩ := onto r orth
  have vn : v ≠ 0 := fun h => rn (by rw [← vr,h,zero_vecMul])
  let _ : AddCommGroup (Output (a.rescale c) η J) := LinearMap.addCommGroup
  have same : (A v).range = Y := by
    apply Submodule.eq_of_le_of_finrank_le (K:=K) (V:=Output (a.rescale c) η J) (sub v)
    have e := (A v).finrank_range_add_finrank_ker
    have d : finrank K (A v).ker = 2 := by
      unfold A
      rw [sight_kernel]
      exact narrow.blocked v vn
    rw [d,show finrank K (V K) = 4 by simp [V]] at e
    rw [dy]
    have d2 := Nat.add_right_cancel (show finrank K (A v).range + 2 = 2+2 from e)
    exact d2.ge
  obtain ⟨s,sy⟩ := exists_dotProduct_eq_one _ (show F.D r ≠ 0 from
    fun h => rn (F.inv (h.trans (map_zero _).symm)))
  have unit : φ (A v s) = 1 := by rw [eval,vr,sy]
  obtain ⟨b,hb,_,bn,all⟩ := plane_components (X:=Output (a.rescale c) η J) Y dy φ (A v s)
    (sub v ⟨s,rfl⟩) unit
  refine ⟨⟨(A v s).comp inc,b.comp inc,?_,?_⟩⟩
  · obtain ⟨t,rfl⟩ := same.ge hb
    rw [eval,vr] at bn
    refine ⟨t,bn,?_⟩
    intro w
    rw [← vr]
    exact (word_relation a η f c J R fn rd w v t).symm
  · intro u hu t
    obtain ⟨q,rfl⟩ := onto _ hu
    obtain ⟨k,hk⟩ := all _ (sub q ⟨t,rfl⟩)
    refine ⟨k,?_⟩
    intro w
    have e : A q t = φ (A q t) • A v s + k • b := hk
    rw [eval] at e
    exact (word_relation a η f c J R fn rd w q t).symm.trans
      (congrArg (fun h : Output (a.rescale c) η J => (h (inc w)).val) e)

end
end Moving39
