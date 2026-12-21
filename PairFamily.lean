module

public import Decode
public import Discrepancy

@[expose] public section

/-! The eight-dimensional hyperplane of tests in the last step
comes from two sources. If there are only four full tests, the
test space on every pair has dimension at least six. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}
namespace TripleRead
variable (T : TripleRead a η r S)

theorem belongs {B : InputSpace η} {v : V K} {w : I → K}
    (hr : words a η r * w ∈ B0 a η) (hs : words a η v * w ∈ B0 a η)
    (er : T.matrixAt r B = block a η w r) (es : T.matrixAt v B = block a η w v) :
    B ∈ (T.compatibilityRow v).ker := by
  rw [T.product,er,es,(recover_block hr).1,(recover_block hs).1,mul_left_comm]

theorem full_family :
    ∃ H : Submodule K (InputSpace η), finrank K H = finrank K (fullZ a η) ∧
      ∀ v, H ≤ (T.compatibilityRow v).ker := by
  have ok (v : V K) (w : I → K) (hw : w ∈ fullZ a η) :
      words a η v * w ∈ B0 a η := mem_conductor.mp hw _ (words_mem _ _ _)
  have kill (w : I → K) (hw : w ∈ fullZ a η) : T.l ᵥ* block a η w r = 0 := by
    have h : response a η r T.l = 0 := by
      rw [← T.out,show T.Q r T.l = 0 from T.unit,map_zero]
    exact DFunLike.congr_fun h ⟨w,hw⟩
  let R := T.decode (fullZ a η) (ok r)
  refine ⟨R.range,LinearMap.finrank_range_of_inj (T.decode_inj _ _ kill),?_⟩
  rintro v _ ⟨z,rfl⟩
  exact T.belongs (ok r _ z.property) (ok v _ z.property)
    (T.decode_full _ _ le_rfl _ _) (T.decode_full _ _ le_rfl _ _)

variable [IsAlgClosed K]

theorem pair_family (D : Located a η f) (ed : D.row = r)
    (s : V K) (fs : f ⬝ᵥ s = 0) (out : s ∉ Submodule.span K {r})
    (kill : ∀ z ∈ pairZ a η r s, T.l ᵥ* block a η z r = 0) :
    finrank K (pairZ a η r s) ≤ finrank K (T.compatibilityRow s).ker := by
  let H := pairZ a η r s
  have hr (z : I → K) (hz : z ∈ H) : words a η r * z ∈ B0 a η :=
    ((plane_mem _ _ _ _).mp hz).1
  have hs (z : I → K) (hz : z ∈ H) : words a η s * z ∈ B0 a η :=
    ((plane_mem _ _ _ _).mp hz).2
  have p := D.pair s fs (by rwa [ed])
  rw [ed] at p
  have sub : (T.decode H hr).range ≤ (T.compatibilityRow s).ker := by
    rintro _ ⟨z,rfl⟩
    exact T.belongs (hr _ z.property) (hs _ z.property)
      (T.decode_unit H hr kill z) (T.decode_pair H hr kill _ hs D ed fs p z)
  have le := Submodule.finrank_mono sub
  rwa [LinearMap.finrank_range_of_inj (T.decode_inj _ _ kill)] at le

section Stable
variable {k Z W Y : Type*} [Field k]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
  [AddCommGroup W] [Module k W] [AddCommGroup Y] [Module k Y]

def StableFive (F : W →ₗ[k] Z →ₗ[k] Y) : Prop :=
  ∀ x : W, finrank k (F x).ker ≤ 5 →
    ∃ U : Set W, OpenLine k U ∧ x ∈ U ∧ ∀ v ∈ U, finrank k (F v).ker ≤ 5

theorem stable_five (F : W →ₗ[k] Z →ₗ[k] Y) : StableFive F := by
  intro x h
  exact ⟨_,kernel_open F 5,h,fun _ h => h⟩

end Stable

theorem six_tests (low : finrank K (fullZ a η) ≤ 4) (v : V K) :
    6 ≤ finrank K (T.compatibilityRow v).ker := by
  by_contra! h
  have stable := stable_five (k:=K) (Z:=InputSpace η) (W:=V K) (Y:=I → K) T.compatibilityRow
  obtain ⟨U,op,hv,all⟩ := stable v (Nat.le_of_lt_succ h)
  apply T.root.open_conflict op ⟨v,hv⟩
  intro f g hf hg D E ed ee s hs fs gs
  by_contra ne
  obtain ⟨out,kill⟩ := T.at_disagreement D E ed ee fs gs ne
  have cap := T.pair_family D ed s fs out kill
  have sn : s ≠ 0 := fun e => out (by rw [e];exact Submodule.zero_mem _)
  have lower := pair_lower T.root.win hf.1 _ _ T.root.rn sn hf.2 fs
  have test : finrank K (T.compatibilityRow s).ker ≤ 5 := all _ hs
  omega

end TripleRead
end
end Five39
