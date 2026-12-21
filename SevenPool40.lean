module

public import ExactOpen40

@[expose] public section

/-! Measuring the one-dimensional defect recovers every center. Together with the three full words their lifts span at least seven dimensions. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.DoubleColumn Length39.Projected
variable {θ : V K} {y : I → K}

abbrev EPool (a : Square K I) (η : V K) := pool a η (exactSet a η)

def scalarRead (G : Gap a η) : (I → K) →ₗ[K] Dual K (V K) where
  toFun y := G.ℓ η y
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro u
    change G.σ (words a η u * (x+y)) = G.σ (words a η u * x) + G.σ (words a η u * y)
    rw [mul_add,map_add]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro u
    change G.σ (words a η u * (c • x)) = c • G.σ (words a η u * x)
    rw [mul_smul_comm,map_smul]

theorem ExactChart.in_read (E : ExactChart a η f) (G : Gap a η) :
    dotProductEquiv K (Fin 4) f ∈ (EPool a η).map (scalarRead G) := by
  obtain ⟨y,hy,out⟩ := E.active
  have ne : scalarRead G y ≠ 0 := by
    intro e
    apply out
    apply (fullZ_iff _ _ E.scene.prep.hη _).mpr
    intro u
    have m := G.remove _ (E.lifted hy u)
    rw [show G.σ (words a η u * y) = 0 from DFunLike.congr_fun e u,zero_smul,sub_zero] at m
    exact m
  have sub (u : V K) (hu : f ⬝ᵥ u = 0) : scalarRead G y u = 0 :=
    LinearMap.mem_ker.mp (G.zero ((atZ_iff _ _ _ _).mp hy _ hu))
  have fn : f ≠ 0 := by
    intro e
    apply ne
    apply LinearMap.ext
    intro u
    exact sub u (by rw [e,zero_dotProduct])
  have nz : dotProductEquiv K (Fin 4) f ≠ 0 := fun e =>
    fn ((dotProductEquiv K _).injective (e.trans (map_zero _).symm))
  obtain ⟨c,hc⟩ := scalar_factor nz sub
  have eq : scalarRead G y = c • (dotProductEquiv K (Fin 4) f) := by
    apply LinearMap.ext
    intro u
    rw [hc,LinearMap.smul_apply,smul_eq_mul,mul_comm]
  have cn : c ≠ 0 := fun h => ne (by rw [eq,h,zero_smul])
  apply (Submodule.smul_mem_iff _ cn).mp
  rw [← eq]
  rw [← global_fibre] at hy
  exact ⟨y,fibre_in _ _ (show f ∈ exactSet a η from E) hy,rfl⟩

theorem pool_lifted (a : Square K I) (η u : V K) :
    EPool a η ≤ (dualTest a η).ker.comap (LinearMap.mulLeft K (words a η u)) := by
  apply iSup_le
  intro f
  rw [global_fibre]
  exact fun _ h => ExactChart.lifted f.property h u

theorem JumpSet.seven [CharZero K] [IsAlgClosed K] (A : JumpSet a η S)
    (rect : RectBound K 3 33) (G : Gap a η) : 7 ≤ finrank K (EPool a η) := by
  let T := scalarRead G
  let L := (EPool a η).map T
  have wide := A.all_exact rect (L.comap (dotProductEquiv K _).toLinearMap)
    (fun _ h => ExactChart.in_read h G)
  have top : L = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨f,rfl⟩ := (dotProductEquiv K (Fin 4)).surjective x
    exact wide.ge trivial
  have four : finrank K L = 4 := by rw [top,finrank_top,Subspace.dual_finrank_eq];simp [V]
  obtain ⟨f,_,e⟩ := A.dense rect Set.univ (by intro x hx y; simp) Set.univ_nonempty
  have sub : fullZ a η ≤ EPool a η ⊓ T.ker := by
    intro z hz
    refine ⟨fibre_in _ _ (show f ∈ exactSet a η from e) ?_,LinearMap.mem_ker.mpr ?_⟩
    · rw [global_fibre]
      exact (atZ_iff _ _ _ _).mpr (fun u _ => mem_conductor.mp hz _ (words_mem _ _ u))
    apply LinearMap.ext
    intro u
    exact LinearMap.mem_ker.mp (G.zero (mem_conductor.mp hz _ (words_mem _ _ u)))
  exact (show ∀ a b c d : ℕ, a=4 → c=3 → c≤b → a+b=d → 7≤d by omega)
    _ _ _ _ four A.full (Submodule.finrank_mono sub) (count_kernel T (EPool a η))

end
end Length39.Four
