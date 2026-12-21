module

public import ThreeSym40

@[expose] public section

/-! If two first words share too small a space of row values on a common direction, injectivity on the full test matrices fails. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]


open Length39.Four.Chart
variable {D : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
variable {G : Submodule K (Rect K)}
variable {B : D →ₗ[K] P3 K →ₗ[K] Rect K}

structure Signal (G : Submodule K (Rect K)) (B : D →ₗ[K] P3 K →ₗ[K] Rect K) : Prop where
  cap : finrank K G ≤ 3
  two : 2 ≤ finrank K D
  inside : ∀ d, (B d).range ≤ G
  sym : ∀ d x y, B d x y = B d y x
  faithful : Function.Injective B
  cost : ∀ (X W : Submodule K (P3 K)) (S : Submodule K (V K)),
    4 ≤ finrank K X + finrank K W → finrank K S ≤ 1 →
    (∀ d, ∀ x ∈ X, ∀ w ∈ W, B d x w = 0) →
    (∀ C ∈ G, ∀ x ∈ X, C x ∈ S) → False

namespace Signal
variable (A : Signal G B)
include A

omit [FiniteDimensional K D] in
theorem no_common (r : P3 K) (rn : r ≠ 0) (kill : ∀ d, B d r = 0) : False := by
  let eval := fun v : P3 K => (LinearMap.applyₗ (M₂:=V K) v : Rect K →ₗ[K] V K)
  let R := G.map (eval r)
  have high : 2 ≤ finrank K (G ⊓ (eval r).ker : Submodule K (Rect K)) := by
    by_contra! low
    let L := G ⊓ (eval r).ker
    have small (d : D) : (B d).range ≤ L := by
      rintro _ ⟨x,rfl⟩
      refine ⟨A.inside d ⟨x,rfl⟩,?_⟩
      change B d x r = 0
      rw [A.sym,kill,LinearMap.zero_apply]
    let _ : Nontrivial D := Module.nontrivial_of_finrank_pos ((by decide : 0 < 2).trans_le A.two)
    obtain ⟨d,dn⟩ := exists_ne (0 : D)
    obtain ⟨u,hu⟩ := DFunLike.ne_iff.mp (show B d ≠ 0 from
      fun h => dn (A.faithful (h.trans (map_zero _).symm)))
    have nz : B d u ≠ 0 := hu
    have eq := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (small d ⟨u,rfl⟩))
      ((Nat.le_of_lt_succ low).trans_eq (finrank_span_singleton nz).symm)
    have detect : Function.Injective (B.flip u) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro z h
      apply A.faithful
      rw [map_zero]
      apply LinearMap.ext
      intro x
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge (small z ⟨x,rfl⟩))
      have nz' : B d u u ≠ 0 := by
        intro e
        apply nz
        apply LinearMap.ext
        intro y
        obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (eq.ge (small d ⟨y,rfl⟩))
        rw [A.sym,← ht,LinearMap.smul_apply,e,smul_zero,LinearMap.zero_apply]
      have hit := DFunLike.congr_fun hc u
      rw [LinearMap.smul_apply,A.sym z x u,show B z u = 0 from h,LinearMap.zero_apply] at hit
      rw [← hc,(smul_eq_zero.mp hit).resolve_right nz',zero_smul,LinearMap.zero_apply]
    have sub : (B.flip u).range ≤ L := by
      rintro _ ⟨x,rfl⟩
      exact small x ⟨u,rfl⟩
    have dim := Submodule.finrank_mono sub
    rw [LinearMap.finrank_range_of_inj detect] at dim
    exact low.not_ge (A.two.trans dim)
  have rank : finrank K R ≤ 1 :=
    (show ∀ i j k : ℕ, 2 ≤ j → i+j=k → k ≤ 3 → i ≤ 1 by omega)
      _ _ _ high (count_kernel (eval r) G) A.cap
  apply A.cost (Submodule.span K {r}) ⊤ R _ rank
  · intro d x hx w _
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul,kill,smul_zero,LinearMap.zero_apply]
  · intro C hC x hx
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul]
    exact R.smul_mem _ ⟨C,hC,rfl⟩
  rw [finrank_span_singleton rn,finrank_top]
  simp [P3]

end Signal

end
end Length39.Four.Relations
