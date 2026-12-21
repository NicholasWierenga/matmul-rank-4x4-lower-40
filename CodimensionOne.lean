module

public import Rank38

@[expose] public section

/-! Suppose M D is just one dimension larger than D and contains
no nonzero M-invariant space. A nonconstant multiplier must
preserve D. -/
namespace Rank39
open Module
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (M D E : Submodule K (I → K))

def stable (y : I → K) (D : Submodule K (I → K)) : Prop := ∀ d ∈ D, y*d ∈ D
def noInvariant : Prop := ∀ U : Submodule K (I → K), U ≤ E → M*U ≤ U → U = ⊥

theorem extra_direction (h : D ≤ E) (small : finrank K E ≤ finrank K D + 1)
    (x : I → K) (hx : x ∈ E) (out : x ∉ D) :
    ∀ v ∈ E, ∃ c : K, v - c • x ∈ D := by
  have sub : D ⊔ Submodule.span K {x} ≤ E :=
    sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  have e : D ⊔ Submodule.span K {x} = E :=
    Submodule.eq_of_le_of_finrank_le sub (by rwa [Submodule.finrank_sup_span_singleton out])
  intro v hv
  obtain ⟨u,hu,_,hm,he⟩ := Submodule.mem_sup.mp (e.ge hv)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨c,by rw [← he,add_sub_cancel_right]; exact hu⟩

theorem extension_stable (h : D ≤ E) (eq : M*D = E) (small : finrank K E ≤ finrank K D + 1)
    (m y d : I → K) (hm : m ∈ M) (hy : y ∈ M) (hd : d ∈ D)
    (out : m*d ∉ D) (inside : y*d ∈ D) : stable y E := by
  intro v hv
  obtain ⟨c,hc⟩ := extra_direction D E h small _ (eq.le (Submodule.mul_mem_mul hm hd)) out _ hv
  have he : y*(v - c • (m*d)) ∈ E := eq.le (Submodule.mul_mem_mul hy hc)
  rw [mul_sub,mul_smul_comm,mul_left_comm y m] at he
  exact (E.sub_mem_iff_left (E.smul_mem c (eq.le (Submodule.mul_mem_mul hm inside)))).mp he

theorem stable_direction (hm : finrank K M = 3) (h : D ≤ E)
    (eq : M*D = E) (small : finrank K E ≤ finrank K D + 1)
    (fresh : noInvariant M E) (dn : D ≠ ⊥) :
    ∃ y ∈ M, y ∉ Submodule.span K {(1 : I → K)} ∧ stable y D := by
  have ex : ∃ x ∈ M, ∃ d ∈ D, x*d ∉ D := by
    by_contra! bad
    exact dn (fresh _ h (Submodule.mul_le.mpr bad))
  obtain ⟨x,hx,d,hd,out⟩ := ex
  obtain ⟨φ,nz,hφ⟩ := Submodule.exists_le_ker_of_notMem out
  let f := (φ.comp (LinearMap.mulRight K d)).domRestrict M
  let W := f.ker.map M.subtype
  have size : 2 ≤ finrank K W := by
    unfold W
    rw [Submodule.finrank_map_subtype_eq]
    have ht := f.finrank_range_add_finrank_ker
    have hi := f.range.finrank_le
    rw [finrank_self] at hi
    omega
  classical
  have out1 : ¬ W ≤ Submodule.span K {(1 : I → K)} := by
    intro sub
    have dim := size.trans (Submodule.finrank_mono sub)
    have le := finrank_span_le_card (R := K) ({1} : Set (I → K))
    simp at le
    omega
  obtain ⟨y,⟨u,hu,rfl⟩,hn⟩ := Set.not_subset.mp out1
  have hy := u.property
  have yd : u.val*d ∈ D := by
    obtain ⟨c,hc⟩ := extra_direction D E h small _ (eq.le (Submodule.mul_mem_mul hx hd)) out _
      (eq.le (Submodule.mul_mem_mul hy hd))
    have z := LinearMap.mem_ker.mp (hφ hc)
    rw [map_sub,show φ (u.val*d) = 0 from hu,map_smul,zero_sub,neg_eq_zero,smul_eq_mul] at z
    rw [(mul_eq_zero.mp z).resolve_right nz,zero_smul,sub_zero] at hc
    exact hc
  have stay := extension_stable M D E h eq small x u.val d hx hy hd out yd
  refine ⟨u.val,hy,hn,?_⟩
  intro e he
  by_contra notin
  have inv : M*E ≤ E := by
    apply Submodule.mul_le.mpr
    intro m mm v hv
    obtain ⟨c,hc⟩ := extra_direction D E h small _ (eq.le (Submodule.mul_mem_mul hy he)) notin _
      (eq.le (Submodule.mul_mem_mul mm he))
    have inside : (m - c • u.val)*e ∈ D := by rw [sub_mul,smul_mul_assoc]; exact hc
    have he' := extension_stable M D E h eq small u.val (m-c • u.val) e hy
      (M.sub_mem mm (M.smul_mem _ hy)) he notin inside _ hv
    rw [sub_mul,smul_mul_assoc] at he'
    exact (E.sub_mem_iff_left (E.smul_mem c (stay _ hv))).mp he'
  exact dn (le_bot_iff.mp (h.trans (fresh E le_rfl inv).le))

end
end Rank39
