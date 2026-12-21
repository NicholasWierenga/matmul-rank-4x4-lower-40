module

public import Shorten

@[expose] public section

/-!
The pencil obtained by shortening forces a conic on six active points.
Two independent relations between the pencil generators supply its equation.
Only a polarization identity is needed, including in characteristic two.
-/
namespace Projection44
open Module MMRank Matrix
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

def detects (p : I → P3 K) (A : Set I) : Prop :=
  ∀ a b c d : P3 K, (∀ i ∈ A, (a ⬝ᵥ p i)*(d ⬝ᵥ p i) = (b ⬝ᵥ p i)*(c ⬝ᵥ p i)) →
    ∀ x : P3 K, (a ⬝ᵥ x)*(d ⬝ᵥ x) = (b ⬝ᵥ x)*(c ⬝ᵥ x)

omit [Fintype I] in
theorem detects_smul (p : I → P3 K) (A : Set I) (h : detects p A)
    (f : I → K) (hf : ∀ i, f i ≠ 0) : detects (fun i => f i • p i) A := by
  intro a b c d he
  apply h
  intro i hi
  have ht := he i hi
  simp only [dotProduct_smul,smul_eq_mul] at ht
  apply mul_left_cancel₀ (mul_ne_zero (hf i) (hf i))
  rw [mul_mul_mul_comm,mul_mul_mul_comm (f i) (f i)]
  exact ht

omit [Fintype I] in
theorem detects_sep (p : I → P3 K) (A : Set I) (h : detects p A)
    (a : P3 K) (ha : a ≠ 0) : ∃ i ∈ A, a ⬝ᵥ p i ≠ 0 := by
  by_contra! hz
  have he := h a 0 0 a (by intro i hi; simp [hz i hi])
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ ha
  have := he x
  rw [dotProduct_comm a x,hx,one_mul,zero_dotProduct,zero_mul] at this
  exact one_ne_zero this

omit [Fintype I] in
theorem polarize (p : I → P3 K) (A : Set I) (h : detects p A)
    (a b c d : P3 K) (he : ∀ j ∈ A, (a ⬝ᵥ p j)*(d ⬝ᵥ p j) = (b ⬝ᵥ p j)*(c ⬝ᵥ p j))
    (i : I) (hc : c ⬝ᵥ p i = 0) (hd : d ⬝ᵥ p i = 0) (j : I) :
    (a ⬝ᵥ p i)*(d ⬝ᵥ p j) = (b ⬝ᵥ p i)*(c ⬝ᵥ p j) := by
  have hh := h a b c d he
  have hx := hh (p i + p j)
  rw [dotProduct_add,dotProduct_add,dotProduct_add,dotProduct_add,hc,hd,zero_add,
    zero_add,add_mul,add_mul,hh (p j)] at hx
  exact add_right_cancel hx

theorem live_element [Infinite K] (D : Submodule K (I → K)) (A : Set I)
    (hd : 0 < finrank K D) (live : ∀ i ∈ A, active D i) :
    ∃ y ∈ D, y ≠ 0 ∧ ∀ i ∈ A, y i ≠ 0 := by
  classical
  let : Nontrivial D := Module.nontrivial_of_finrank_pos hd
  let F : Option A → Submodule K D
    | none => ⊥
    | some i => (coordinateEval D i.val).ker
  have hp (i) : F i ≠ ⊤ := by
    cases i with
    | none => exact bot_ne_top
    | some i =>
      intro h
      exact (coordinateEval_ne_zero_iff _ _).mpr (live i i.property) (LinearMap.ker_eq_top.mp h)
  obtain ⟨y,hy⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F hp
  exact ⟨y.val,y.property,fun h => hy none (by
    rw [show F none = ⊥ from rfl,Submodule.mem_bot]
    exact Subtype.ext h),
    fun i hi => hy (some ⟨i,hi⟩)⟩

theorem conic_contradiction [Infinite K] (p : I → P3 K) (A : Set I)
    (h : detects p A) (w : P3 K →ₗ[K] (I → K)) (hw : Function.Injective w)
    (hv : ∀ a i, w a i = a ⬝ᵥ p i)
    (N : Submodule K (I → K)) (hn : finrank K N = 2)
    (hprod : finrank K (w.range*N) = 4) (live : ∀ i ∈ A, active N i)
    (nz : ∀ m ∈ w.range, ∀ y ∈ N, m*y = 0 → m = 0 ∨ y = 0) : False := by
  classical
  obtain ⟨y,hy,hy0,hyA⟩ := live_element N A (by omega) live
  have hnle : ¬ N ≤ Submodule.span K {y} := by
    intro le
    have hb := Submodule.finrank_mono le
    rw [hn,finrank_span_singleton hy0] at hb
    contradiction
  obtain ⟨x,hx,hxy⟩ := Set.not_subset.mp hnle
  let L : (P3 K × P3 K) →ₗ[K] (I → K) :=
    ((LinearMap.mulRight K x).comp (w.comp (LinearMap.fst K _ _))) +
    ((LinearMap.mulRight K y).comp (w.comp (LinearMap.snd K _ _)))
  have hs : L.range ≤ w.range*N := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact Submodule.add_mem _ (Submodule.mul_mem_mul (show w a ∈ w.range from ⟨a,rfl⟩) hx)
      (Submodule.mul_mem_mul (show w b ∈ w.range from ⟨b,rfl⟩) hy)
  have hd : 2 ≤ finrank K L.ker := by
    have hb := (Submodule.finrank_mono hs).trans hprod.le
    have ht := L.finrank_range_add_finrank_ker
    rw [Module.finrank_prod,show finrank K (P3 K) = 3 by simp [P3]] at ht
    omega
  have nonzero (a b : P3 K) (he : (a,b) ∈ L.ker) (hne : (a,b) ≠ 0) : a ≠ 0 := by
    intro eq
    change w a * x + w b * y = 0 at he
    rw [eq,map_zero,zero_mul,zero_add] at he
    have eb : b = 0 := hw (((nz _ ⟨b,rfl⟩ _ hy he).resolve_right hy0).trans (map_zero _).symm)
    exact hne (by rw [eq,eb]; rfl)
  have hp : L.ker ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨⟨a,b⟩,hab,hne⟩ := L.ker.ne_bot_iff.mp hp
  have ha := nonzero a b hab hne
  obtain ⟨i,hi,hai⟩ := detects_sep p A h a ha
  let ev : L.ker →ₗ[K] K :=
    (LinearMap.proj i).comp (w.comp ((LinearMap.fst K _ _).comp L.ker.subtype))
  have heker : ev.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_self]; omega)
  obtain ⟨⟨⟨c,d⟩,hcd⟩,hci,hncd⟩ := ev.ker.ne_bot_iff.mp heker
  have hc := nonzero c d hcd (fun e => hncd (Subtype.ext e))
  change w c i = 0 at hci
  change w a*x + w b*y = 0 at hab
  change w c*x + w d*y = 0 at hcd
  have hd0 : w d i = 0 := by
    have hi' := congrFun hcd i
    simp only [Pi.add_apply,Pi.mul_apply,hci,zero_mul,zero_add,Pi.zero_apply] at hi'
    exact (mul_eq_zero.mp hi').resolve_right (hyA i hi)
  have det (j : I) (hj : j ∈ A) : (a ⬝ᵥ p j)*(d ⬝ᵥ p j) = (b ⬝ᵥ p j)*(c ⬝ᵥ p j) := by
    have hab' := congrFun hab j
    have hcd' := congrFun hcd j
    simp only [Pi.add_apply,Pi.mul_apply,Pi.zero_apply,hv] at hab' hcd'
    apply mul_right_cancel₀ (hyA j hj)
    linear_combination (a ⬝ᵥ p j) * hcd' - (c ⬝ᵥ p j) * hab'
  rw [hv] at hci hd0
  have eq (j : I) := polarize p A h a b c d det i hci hd0 j
  let v := (a ⬝ᵥ p i) • x + (b ⬝ᵥ p i) • y
  have hvN : v ∈ N := N.add_mem (N.smul_mem _ hx) (N.smul_mem _ hy)
  have hz : w c * v = 0 := by
    funext j
    have hcd' := congrFun hcd j
    simp only [Pi.add_apply,Pi.mul_apply,Pi.zero_apply,hv] at hcd'
    simp only [v,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hv,Pi.zero_apply]
    linear_combination (a ⬝ᵥ p i)*hcd' - (y j)*(eq j)
  have wn : w c ≠ 0 := fun he => hc (hw (he.trans (map_zero _).symm))
  have hv0 : v = 0 := (nz _ ⟨c,rfl⟩ _ hvN hz).resolve_left wn
  apply hxy
  apply (Submodule.smul_mem_iff _ hai).mp
  rw [eq_neg_of_add_eq_zero_left hv0]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y)))

end
end Projection44
