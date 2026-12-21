module

public import FewZeros

@[expose] public section

/-! Every chart of projected dimension seven supplies a blocked
row and a full four-dimensional evaluation. -/
namespace High39.Transfer
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Planes
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {b : V K}

structure Spot (a : Square K I) (η f r b : V K) : Prop where
  rn : r ≠ 0
  incident : f ⬝ᵥ r = 0
  bn : b ≠ 0
  kill : ∀ z ∈ atZ a η f, b ᵥ* block a η z r = 0
  hit : finrank K (evaluatedDual a η r b) = 4

theorem Spot.full (h : Spot a η f r b) : response a η r b = 0 := by
  apply LinearMap.ext
  intro z
  exact h.kill z.val (to_atZ a η f z.property)

theorem spot [IsAlgClosed K] (G : Window a η S 7) (hr : Fintype.card I = 38)
    (hf : f ∈ S) : ∃ r b, Spot a η f r b := by
  obtain ⟨fn,c,J,R,_,rd,_⟩ := G.center f hf
  have dim := (projected_dimension _ _ _ _ _ _ rd fn).trans (G.dim f hf)
  obtain ⟨b,bn,P,dp,kill⟩ := on_chart rd hr dim
  obtain ⟨u,hu,un,few⟩ := few_zeros rd hr P dp
  have vn : u ᵥ* J ≠ 0 := fun h => un (rows_inj _ _ rd.core.hR (h.trans J.vecMulLinear.map_zero.symm))
  have hv : f ⬝ᵥ (u ᵥ* J) = 0 := by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
  refine ⟨u ᵥ* J,b,vn,hv,bn,?_,?_⟩
  · intro z hz
    let w := changeWords a η f c J R fn rd ⟨z,hz⟩
    have e := congrArg Subtype.val (mem_blocked.mp (kill u hu) w)
    change b ᵥ* second (a.rescale c) η J w u = 0 at e
    unfold w at e
    rw [block_chart] at e
    exact e
  apply full_eval G.prep.hn hr bn
  apply le_trans _ few
  refine Set.ncard_le_ncard ?_
  intro i hi
  change (a.toCoefficients.rescale c).alpha (vecMulVec η (u ᵥ* J)) i = 0
  rw [Coefficients.alpha_rescale,LinearMap.comp_apply]
  change ((c i)⁻¹ : Kˣ).val * words a η (u ᵥ* J) i = 0
  rw [show words a η (u ᵥ* J) i = 0 from hi,mul_zero]

omit [Fintype I] in
theorem estimate {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (A : X →ₗ[K] Y) (U W : Submodule K X) (inc : U ≤ W)
    (cap : finrank K W ≤ 26) (hi : finrank K (W.map A) = 4)
    (low : finrank K (U.map A) ≤ 1) : finrank K U ≤ 23 := by
  have le := Submodule.finrank_mono (inf_le_inf_right (A.ker) inc)
  have t := count_kernel A U
  have s := count_kernel A W
  omega

theorem upper_at (hη : η ≠ 0) (hr : Fintype.card I = 38)
    (h : Spot a η f r b) : finrank K (combined a η) ≤ 23 := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  exact estimate (K:=K) (X:=Double K) (Y:=V K) (readAt r b) (combined a η)
    (dualTest a η).range (combined_sub hη) (dual_upper hη hr) h.hit (combined_row h.rn h.full)

theorem value_four [IsAlgClosed K] (G : Window a η S 7) (hr : Fintype.card I = 38)
    (many : 6 ≤ finrank K (fullZ a η)) : finrank K (planeValues a η) = 4 := by
  obtain ⟨f,hf,wide,free⟩ := avoid_chart G hr many
  obtain ⟨b,bn,db⟩ := all_charts G hr hf
  have no : ¬ coordinateHyperplane f ≤ lineOf (response a η) b :=
    fun inc => bn (free b (fun v hv => inc hv))
  obtain ⟨x,_,inj⟩ := chart_inj (response a η) wide bn db no
  have sub : (response a η x).range ≤ planeValues a η :=
    le_iSup (fun v => (response a η v).range) x
  have lo := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]] at lo
  have cap := High39.at_most_five (a:=a) G.prep.hη hr
  by_contra d
  obtain ⟨r,b,hs⟩ := spot G hr hf
  have eq := combined_size (show finrank K (planeValues a η) = 5 by omega) r
    (wide r hs.rn hs.incident)
  have con := upper_at G.prep.hη hr hs
  rw [eq] at con
  omega

end
end High39.Transfer
