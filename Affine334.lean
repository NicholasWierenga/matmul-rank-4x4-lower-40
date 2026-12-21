module

public import Proportion334
public import Dependent334

@[expose] public section

/-! Reflexivity of the pencil spanned by the identity and a
rank-two operator acting nonscalarly on its image. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K : Type*} [Field K] [Infinite K]
variable (X : Submodule K (P K)) (dx : finrank K X = 2) (A B : End3 K)
    (ha : A.range = X) (dep : ∀ y : P K, (y ⨯₃ A y) ⬝ᵥ B y = 0)

def Moves (X : Submodule K (P K)) (A : End3 K) := ∃ y ∈ X, y ⨯₃ A y ≠ 0

include dx ha dep

theorem invariant (mv : Moves X A) : ∀ y ∈ X, B y ∈ X := by
  have good (x : P K) (hx : x ∈ X) (h : x ⨯₃ A x ≠ 0) : B x ∈ X := by
    have ax : A x ∈ X := ha.le ⟨x,rfl⟩
    rw [← wedge_plane X dx x (A x) hx ax h]
    exact dep x
  obtain ⟨x,hx,xm⟩ := mv
  intro y hy
  by_contra bad
  apply xm
  apply cross_extend x y (A x) (A y)
  intro c cn
  rw [← map_smul,← map_add]
  by_contra hn
  have e := good (x+c • y) (X.add_mem hx (X.smul_mem c hy)) hn
  rw [map_add,map_smul] at e
  exact bad ((Submodule.smul_mem_iff _ cn).mp ((X.add_mem_iff_right (good x hx xm)).mp e))

theorem scalar_out (mv : Moves X A) :
    ∃ c : K, (B - c • (LinearMap.id : End3 K)).range ≤ X := by
  obtain ⟨x,hx,xm⟩ := mv
  let f := dotProductBilin K K (x ⨯₃ A x)
  have k : f.ker = X := wedge_plane X dx x (A x) hx (ha.le ⟨x,rfl⟩) xm
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ xm
  have fu : f u = 1 := (dotProduct_comm _ _).trans hu
  refine ⟨f (B u),?_⟩
  rintro _ ⟨y,rfl⟩
  have e : y - f y • u ∈ X := by rw [← k,LinearMap.mem_ker,map_sub,map_smul,fu,smul_eq_mul,mul_one,sub_self]
  have h := invariant X dx A B ha dep ⟨x,hx,xm⟩ _ e
  change B y - f (B u) • y ∈ X
  rw [← k,LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,mul_comm]
  rwa [← k,LinearMap.mem_ker,map_sub,map_smul,map_sub,map_smul,smul_eq_mul] at h

theorem affine (mv : Moves X A) :
    ∃ k c : K, B = k • A + c • (LinearMap.id : End3 K) := by
  obtain ⟨c,hc⟩ := scalar_out X dx A B ha dep mv
  let R := B - c • (LinearMap.id : End3 K)
  have out (u : P K) (hu : u ∉ X) : A u ⨯₃ R u = 0 := by
    by_contra h
    apply hu
    rw [← wedge_plane X dx _ _ (ha.le ⟨u,rfl⟩) (hc ⟨u,rfl⟩) h]
    change (A u ⨯₃ R u) ⬝ᵥ u = 0
    rw [dotProduct_comm,triple_product_permutation,triple_product_permutation]
    change (B u - c • u) ⬝ᵥ (u ⨯₃ A u) = 0
    rw [sub_dotProduct,smul_dotProduct,dot_self_cross,smul_zero,sub_zero,dotProduct_comm,dep]
  obtain ⟨u,hu⟩ : ∃ x, x ∉ X := by
    by_contra! h
    have eq : X = ⊤ := top_unique (fun x _ => h x)
    rw [eq,finrank_top,show finrank K (P K) = 3 by simp [P]] at dx
    omega
  have all (x : P K) : A x ⨯₃ R x = 0 := by
    by_cases hx : x ∈ X
    · apply cross_extend _ (A u) _ (R u)
      intro t tn
      rw [← map_smul,← map_add,← map_smul,← map_add]
      exact out _ (fun e => hu ((Submodule.smul_mem_iff _ tn).mp ((X.add_mem_iff_right hx).mp e)))
    exact out _ hx
  obtain ⟨k,hk⟩ := wedge_proportional A R (ha.symm ▸ dx.ge) all
  exact ⟨k,c,sub_eq_iff_eq_add.mp hk⟩

end
end Rank334

#print axioms Rank334.affine
