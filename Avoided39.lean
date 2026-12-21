module

public import FiniteLines39

@[expose] public section

/-! If the words giving pure tables vary over only finitely
many two-dimensional spaces then their normal directions cannot
fill a three-dimensional hyperplane. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


def entry (i j : Fin 4) : Table K →ₗ[K] V K where
  toFun T := T (Pi.single i 1) j
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

omit [Fintype I] in
theorem visible {d : D} (dn : d ≠ 0) (h : V K) :
    ∃ i j : Fin 4, ∃ c : K, c ≠ 0 ∧ entry i j (simpleTable D h d) = c • h := by
  have live : ∃ i j : Fin 4, d.val (Pi.single i 1) j ≠ 0 := by
    by_contra! all
    apply dn
    apply Subtype.ext
    apply LinearMap.toMatrix'.injective
    ext j i
    simpa only [LinearMap.toMatrix'_apply,Submodule.coe_zero,LinearMap.zero_apply,Pi.zero_apply]
      using all i j
  obtain ⟨i,j,nz⟩ := live
  exact ⟨i,j,_,nz,rfl⟩

omit [Fintype I] in
theorem avoided [Infinite K] {X Λ : Type*} [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] [Finite Λ] (hn : η ≠ 0) (T : X →ₗ[K] Table K)
    (U : Λ → Submodule K X) (small : ∀ t, finrank K (U t) ≤ 2) :
    ∃ h : coordinateHyperplane η, h ≠ 0 ∧
      ∀ w : X, ∀ d : D, d ≠ 0 → T w = simpleTable D h.val d → ∀ t, w ∉ U t := by
  let H := coordinateHyperplane η
  have dh : finrank K H = 3 := by have e := hyper_dim _ hn; unfold H;omega
  let L : Option (Λ × Fin 4 × Fin 4) → Submodule K H
    | none => ⊥
    | some (t,i,j) => ((U t).map ((entry i j).comp T)).comap H.subtype
  have proper (s) : L s ≠ ⊤ := by
    intro top
    rcases s with _ | ⟨t,i,j⟩
    · have h := congrArg (fun S : Submodule K H => finrank K S) top
      change finrank K (⊥ : Submodule K H) = finrank K (⊤ : Submodule K H) at h
      rw [finrank_bot,finrank_top,dh] at h
      contradiction
    let P := ((U t).map ((entry i j).comp T))
    have sub : H ≤ P := fun x hx =>
      (show (⟨x,hx⟩ : H) ∈ L (some (t,i,j)) by rw [top];trivial)
    have e := (Submodule.finrank_mono sub).trans ((Submodule.finrank_map_le _ _).trans (small t))
    rw [dh] at e
    contradiction
  obtain ⟨h,avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top L proper
  refine ⟨h,fun e => avoid none e,?_⟩
  intro w d dn eq t hw
  obtain ⟨i,j,c,cn,ev⟩ := visible dn h.val
  apply avoid (some (t,i,j))
  change h.val ∈ (U t).map ((entry i j).comp T)
  apply (Submodule.smul_mem_iff _ cn).mp
  exact ⟨w,hw,by rw [LinearMap.comp_apply,eq,ev]⟩

end
end Length39.Section
