module

public import LocalConstant

@[expose] public section

/-! Two independent full-support rows on one chart allow the
constant value space to be lifted in every center direction. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable {n : ℕ}
theorem two_units [Infinite K] (G : Window a η S n) (hr : Fintype.card I = 38) (hf : f ∈ S) :
    ∃ r s, r ≠ 0 ∧ s ≠ 0 ∧ s ∉ Submodule.span K {r} ∧ Live a η r ∧ Live a η s ∧
      r ⬝ᵥ f = 0 ∧ s ⬝ᵥ f = 0 := by
  classical
  obtain ⟨fn,c,J,R,_,rd,_⟩ := G.center f hf
  obtain ⟨u,hu⟩ := rd.core.h1
  let r := u ᵥ* J
  have one : words (a.rescale c) η r = 1 := hu
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have rn : r ≠ 0 := fun e => zero_ne_one (by rw [e,map_zero] at one;exact one)
  have rf : r ⬝ᵥ f = 0 := by unfold r;rw [← dotProduct_mulVec,rd.hf,dotProduct_zero]
  have live : Live a η r := by
    intro i h
    have he : (a.toCoefficients.rescale c).alpha (vecMulVec η r) i = 1 := congrFun one i
    rw [Coefficients.alpha_rescale,LinearMap.comp_apply] at he
    change ((c i)⁻¹ : Kˣ).val * words a η r i = 1 at he
    rw [h,mul_zero] at he
    exact zero_ne_one he
  obtain ⟨x,out,xf,_⟩ := choose_axis rn fn fn
  let L := fun i => ((LinearMap.proj i).comp (words a η)).ker
  have avoid := Set.finite_iUnion (fun i => (outside_open (L i)) r (live i) x)
  obtain ⟨t,ht⟩ := (avoid.insert 0).exists_notMem
  have tn : t ≠ 0 := fun h => ht (Or.inl h)
  have inside : r ∈ Submodule.span K {r} := Submodule.subset_span (Set.mem_singleton _)
  have other : r + t • x ∉ Submodule.span K {r} :=
    fun h => out ((Submodule.smul_mem_iff _ tn).mp ((Submodule.add_mem_iff_right _ inside).mp h))
  have sn : r + t • x ≠ 0 := fun e => other (by rw [e];exact Submodule.zero_mem _)
  refine ⟨r,r+t • x,rn,sn,other,live,?_,rf,?_⟩
  · intro i e
    apply ht
    right
    exact Set.mem_iUnion.mpr ⟨i,fun h => h e⟩
  rw [add_dotProduct,smul_dotProduct,dotProduct_comm x f,xf,rf,smul_zero,zero_add]

theorem all_in_slice [Infinite K] (G : Window a η S n) (hr : Fintype.card I = 38)
    (cond : Case n (finrank K (fullZ a η))) (live : Live a η r) (rn : r ≠ 0)
    (hf : f ∈ S) (rf : r ⬝ᵥ f = 0) (v : V K) (vg : ∀ x ∈ S, x ⬝ᵥ v ≠ 0)
    (y : QuotB a η) (hy : y ∈ values (globalDefect a η) v f)
    (g : V K) (rg : r ⬝ᵥ g = 0) : tensor g y ∈ (globalDefect a η).range := by
  let P := coordinateHyperplane r
  let T := S ∩ (P : Set (V K))
  have A := local_constant G hr cond live rn hf rf v vg
  have good (x : V K) (hx : x ∈ T) : tensor x y ∈ (globalDefect a η).range := by
    have eq := A.constant f ⟨hf,rf⟩ x hx
    rw [local_values a η v ((dotProduct_comm _ _).trans rf),
      local_values a η v ((dotProduct_comm _ _).trans hx.2)] at eq
    obtain ⟨z,hz,h⟩ := eq.le hy
    rw [← h]
    refine ⟨(x ⬝ᵥ v) • z,?_⟩
    apply LinearMap.ext
    intro u
    change globalDefect a η ((x ⬝ᵥ v) • z) u = (x ⬝ᵥ u) • globalDefect a η z v
    rw [map_smul,LinearMap.smul_apply,fibre_value _ x z hz v (vg _ hx.1) u,
      smul_smul,mul_div_cancel₀ _ (vg _ hx.1)]
  have span : Submodule.span K T = P := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (fun _ h => h.2))
    by_contra! small
    have dp : finrank K P = 3 := Nat.add_right_cancel (hyper_dim r rn)
    obtain ⟨x,hx,out⟩ := A.wide _ (Nat.le_of_lt_succ (show finrank K (Submodule.span K T) < 3 from small.trans_eq dp))
    exact out (Submodule.subset_span hx)
  have sub : P ≤ (globalDefect a η).range.comap (tensor.flip y) := by
    rw [← span]
    exact Submodule.span_le.mpr (fun x hx => good x hx)
  exact sub rg

end
end High39
