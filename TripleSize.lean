module

public import Defect
public import CoverThree

@[expose] public section

/-! The fibre spaces on three independent centers form a direct
sum modulo the common kernel. -/
namespace Moving39
open Module MMRank Projection44
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y)

variable (S : Set (V K)) (n : ℕ)
variable (size : ∀ f ∈ S, finrank K (fibre Q f) = n)

include size in
theorem pair_size (f : V K) (hf : f ∈ S) (g : V K) (hg : g ∈ S)
    (out : g ∉ Submodule.span K {f}) :
    finrank K ↥(fibre Q f ⊔ fibre Q g : Submodule K X) + finrank K Q.ker = n+n := by
  have inter := fibre_inf Q g _ out (fibre Q f) (defect_core _ _) (by
    intro u hu x hx
    exact hx _ (hu _ (Submodule.subset_span (Set.mem_singleton _))))
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (fibre Q g) (fibre Q f)
  rwa [inter, size _ hg,size _ hf,sup_comm] at eq

omit [FiniteDimensional K X] in
theorem pair_in (f g : V K) (u : V K) (hf : f ⬝ᵥ u = 0) (hg : g ⬝ᵥ u = 0) :
    fibre Q f ⊔ fibre Q g ≤ (Q.flip u).ker :=
  sup_le (fun _ h => h _ hf) (fun _ h => h _ hg)

include size in
theorem triple_lower (wide : coversThree S)
    (H : Submodule K X) (sub : ∀ f ∈ S, fibre Q f ≤ H) :
    3*n ≤ finrank K H + 2*finrank K Q.ker := by
  obtain ⟨f,hf,g,hg,gn,h,hh,hn⟩ := triple S wide
  let A := fibre Q f ⊔ fibre Q g
  have na : finrank K A + finrank K Q.ker = n+n := pair_size Q S n size f hf g hg gn
  have hi := fibre_inf Q h _ hn A ((defect_core _ _).trans le_sup_left) (by
    intro u hu
    exact pair_in Q _ _ u (hu _ (Submodule.subset_span (by simp)))
      (hu _ (Submodule.subset_span (by simp))))
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (fibre Q h) A
  rw [hi,size _ hh] at eq
  have upper : fibre Q h ⊔ A ≤ H := sup_le (sub h hh) (sup_le (sub f hf) (sub g hg))
  have d := Submodule.finrank_mono upper
  omega

include size in
theorem triple_row (wide : coversThree S) :
    ∃ u : V K, (∃ f ∈ S, f ⬝ᵥ u ≠ 0) ∧
      finrank K (Q.flip u).range + 2*n ≤ finrank K X + finrank K Q.ker := by
  obtain ⟨f,hf,g,hg,gn,h,hh,hn⟩ := triple S wide
  obtain ⟨u,un,van⟩ := separate_row _ h hn
  have le := pair_in Q f g u (van _ (Submodule.subset_span (by simp)))
      (van _ (Submodule.subset_span (by simp)))
  have bound := Submodule.finrank_mono le
  have sum := pair_size Q S n size f hf g hg gn
  have dim := (Q.flip u).finrank_range_add_finrank_ker
  exact ⟨u,⟨h,hh,un⟩,by omega⟩

end
end Moving39
