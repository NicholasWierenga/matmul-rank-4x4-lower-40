module

public import LocalLift

@[expose] public section

/-! The full direction plus all incident lifts span at least ten
independent words. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable {a η} {S : Set (V K)} {F : Factor a η}
namespace Incidence
variable (B : Incidence a η S F)


theorem wide [Infinite K] : coversThree B.T := by
  intro L small
  obtain ⟨f,hf⟩ := B.live
  by_cases h : f ∈ L
  case neg => exact ⟨_,hf,h⟩
  have p := B.p_dim
  have out : ¬ B.P ≤ L := fun e => (by decide : ¬(3:ℕ) ≤ 2) (p.ge.trans ((Submodule.finrank_mono e).trans small))
  obtain ⟨g,hg,gn⟩ := Set.not_subset.mp out
  obtain ⟨c,hc⟩ := ((B.line f hf g hg).insert 0).exists_notMem
  have cn : c ≠ 0 := fun e => hc (Or.inl e)
  exact ⟨_,by_contra (fun e => hc (Or.inr e)),fun e =>
    gn ((Submodule.smul_mem_iff _ cn).mp ((L.add_mem_iff_right h).mp e))⟩

theorem span_at (G : Window a η S 4) (one : finrank K (fullZ a η) = 1)
    (f : V K) (hf : f ∈ B.T) :
    fullZ a η ⊔ (B.lift f).range = atZ a η f := by
  have fp := B.inP hf
  have fn := (G.center f (B.sub hf)).1
  have le : fullZ a η ⊔ (B.lift f).range ≤ atZ a η f := by
    apply sup_le (to_atZ a η f)
    rintro _ ⟨k,rfl⟩
    exact B.at_center f fp k
  have inj : Function.Injective (B.lift f) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro k hk
    exact B.lift_zero _ fp fn k (by rw [hk];exact Submodule.zero_mem _)
  have disj : fullZ a η ⊓ (B.lift f).range = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨hw,⟨k,rfl⟩⟩
    rw [B.lift_zero _ fp fn k hw,map_zero]
    exact Submodule.zero_mem _
  have h := Submodule.finrank_sup_add_finrank_inf_eq (fullZ a η) (B.lift f).range
  rw [disj,finrank_bot,one,LinearMap.finrank_range_of_inj inj,B.dim] at h
  apply Submodule.eq_of_le_of_finrank_le le
  rw [G.dim _ (B.sub hf)]
  omega

theorem ten [Infinite K] (G : Window a η S 4) (one : finrank K (fullZ a η) = 1)
    (H : Submodule K (I → K)) (sub : ∀ f ∈ B.T, atZ a η f ≤ H) :
    10 ≤ finrank K H := by
  let Q : (I → K) →ₗ[K] V K →ₗ[K] QuotB a η :=
    { toFun := fun z => (B0 a η).mkQ.comp ((LinearMap.mulRight K z).comp (words a η))
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro u
        change (B0 a η).mkQ (words a η u * (x+y)) =
          (B0 a η).mkQ (words a η u * x) + (B0 a η).mkQ (words a η u * y)
        rw [mul_add,map_add]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro u
        change (B0 a η).mkQ (words a η u * (c • x)) =
          c • (B0 a η).mkQ (words a η u * x)
        rw [mul_smul_comm,map_smul] }
  have eq (f : V K) : fibre Q f = atZ a η f := by
    ext z
    rw [atZ_iff]
    exact ⟨fun h u hu => (Submodule.Quotient.mk_eq_zero _).mp (h u hu),
      fun h u hu => (Submodule.Quotient.mk_eq_zero _).mpr (h u hu)⟩
  have ker : Q.ker = fullZ a η := by
    ext z
    rw [fullZ_iff _ _ G.prep.hη,LinearMap.mem_ker]
    exact ⟨fun h u => (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun h u),
      fun h => LinearMap.ext (fun u => (Submodule.Quotient.mk_eq_zero _).mpr (h u))⟩
  have lo := triple_lower Q B.T 4 (fun f hf => by rw [eq,G.dim _ (B.sub hf)])
    B.wide H (fun f hf => by rw [eq];exact sub f hf)
  rw [ker,one] at lo
  omega

end Incidence
end
end Moving39
