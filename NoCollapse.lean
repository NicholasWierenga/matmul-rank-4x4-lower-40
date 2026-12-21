module

public import IncidentRank

@[expose] public section

/-! The four incident matrices cannot all have columns on the
same distinguished line. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable {a η} {S : Set (V K)} {F : Factor a η}
namespace Incidence
variable (B : Incidence a η S F)

theorem no_collapse (prep : Prepared a η) (one : finrank K (fullZ a η) = 1)
    (f : V K) (hf : f ∈ B.P) (fn : f ≠ 0)
    (u : V K) (un : u ≠ 0) (hu : f ⬝ᵥ u = 0)
    (collapse : ∀ s : V K, s ⬝ᵥ F.D u = 0 → B.panel f u s = 0) : False := by
  obtain ⟨p,hp⟩ := exists_dotProduct_eq_one _ (show F.D u ≠ 0 from
    fun h => un (F.inv (h.trans (map_zero _).symm)))
  let W := B.spanAt f
  let T := ((vecMulBilin K K p).comp ((block a η).flip u)).domRestrict W
  have kill (z : W) (s : V K) (hs : s ⬝ᵥ F.D u = 0) : s ᵥ* block a η z.val u = 0 := by
    obtain ⟨w,hw,_,⟨k,rfl⟩,e⟩ := Submodule.mem_sup.mp z.property
    rw [← e,map_add,LinearMap.add_apply,vecMul_add]
    have m : s ᵥ* block a η (B.lift f k) u = 0 := DFunLike.congr_fun (collapse s hs) k
    rw [m,add_zero]
    change s ᵥ* realize a η ⟨w,hw⟩ u = 0
    rw [F.eq,vecMul_vecMulVec,hs,zero_smul]
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have e : p ᵥ* block a η z.val u = 0 := hz
    apply Subtype.ext
    apply B.block_faithful prep f hf u un hu z.val (B.span_le _ hf z.property)
    ext i j
    let x : V K := Pi.single i 1
    have m := kill z (x-(x ⬝ᵥ F.D u) • p)
      (by rw [sub_dotProduct,smul_dotProduct,hp,smul_eq_mul,mul_one,sub_self])
    rw [sub_vecMul,smul_vecMul,e,smul_zero,sub_zero] at m
    simpa [x] using congrFun m j
  have le : T.range ≤ coordinateHyperplane η := by
    rintro _ ⟨z,rfl⟩
    exact (mem_matricesInto _ _).mp (block_mem _ _ (B.span_le _ hf z.property) hu) ⟨p,rfl⟩
  have cap := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj hi,show finrank K W = 4 from B.span_size one _ hf fn] at cap
  have h := hyper_dim η prep.hη
  omega

end Incidence
end
end Moving39
