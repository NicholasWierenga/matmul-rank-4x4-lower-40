module

public import ConcurrentDrop40
public import FourReadings

@[expose] public section

/-! Two independent reciprocal relations on three maps would force a one-dimensional evaluation. -/
namespace Length39.Four.Chart
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Last
noncomputable section
variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] P3 K →ₗ[K] V K}


structure Triple (T : H →ₗ[K] P3 K →ₗ[K] V K) : Prop where
  size : finrank K H = 3
  inj : Function.Injective T
  high : ∀ u : P3 K, u ≠ 0 → 2 ≤ finrank K (T.flip u).range

def Reciprocal (T : H →ₗ[K] P3 K →ₗ[K] V K) (F : P3 K →ₗ[K] H) : Prop :=
  ∀ x y, T (F x) y = T (F y) x

namespace Triple
variable (A : Triple T)
include A

theorem small (u : P3 K) (un : u ≠ 0) : finrank K (T.flip u).ker ≤ 1 := by
  have := A.high u un
  have := (T.flip u).finrank_range_add_finrank_ker
  have := A.size
  omega

theorem tiny {F : P3 K →ₗ[K] H} (p : Reciprocal T F) (u : P3 K) (un : u ≠ 0)
    (zero : F u = 0) : finrank K F.range ≤ 1 := by
  apply le_trans _ (A.small u un)
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  change T (F x) u = 0
  rw [p,zero,map_zero,LinearMap.zero_apply]

theorem dependent {F G : P3 K →ₗ[K] H} (p : Reciprocal T F) (q : Reciprocal T G)
    (fn : F ≠ 0) (smallF : finrank K F.range ≤ 1) :
    G ∈ Submodule.span K {F} := by
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp fn
  have xn : F x ≠ 0 := hx
  have line : Submodule.span K {F x} = F.range :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨_,rfl⟩)
      (smallF.trans_eq (finrank_span_singleton xn).symm)
  have act : T (F x) x ≠ 0 := by
    intro e
    apply xn
    apply A.inj
    rw [map_zero]
    apply LinearMap.ext
    intro y
    obtain ⟨t,h⟩ := Submodule.mem_span_singleton.mp (line.ge (show F y ∈ F.range from ⟨_,rfl⟩))
    rw [p,← h,map_smul,LinearMap.smul_apply,e,smul_zero,LinearMap.zero_apply]
  have zeroG : ∃ y, y ≠ 0 ∧ G y = 0 := by
    by_contra! all
    have inj := (injective_iff_map_eq_zero G).mpr
      (fun y h => by_contra (fun n => all y n h))
    have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank K (P3 K) = finrank K H by rw [A.size];simp [P3])).mp inj
    obtain ⟨y,hy⟩ := surj (F x)
    have yn : y ≠ 0 := fun e => xn (hy.symm.trans (by rw [e,map_zero]))
    have lo : 2 ≤ finrank K (F.range.map (T.flip x)) := by
      apply (A.high _ yn).trans
      apply Submodule.finrank_mono
      rintro _ ⟨z,rfl⟩
      obtain ⟨w,rfl⟩ := surj z
      refine ⟨F w,⟨_,rfl⟩,?_⟩
      change T (F w) x = T (G w) y
      rw [p,← hy,q]
    exact (by decide : ¬ (2:ℕ) ≤ 1) (lo.trans ((Submodule.finrank_map_le _ _).trans smallF))
  obtain ⟨u,un,hg⟩ := zeroG
  have smallG := A.tiny q _ un hg
  have dim := G.finrank_range_add_finrank_ker
  have dim' := F.finrank_range_add_finrank_ker
  have cut := Submodule.finrank_sup_add_finrank_inf_eq G.ker F.ker
  have top := (G.ker ⊔ F.ker).finrank_le
  rw [show finrank K (P3 K) = 3 by simp [P3]] at dim dim' top
  obtain ⟨y,hy,yn⟩ := (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp
    (show 1 ≤ finrank K ↥(G.ker ⊓ F.ker : Submodule K (P3 K)) by omega))
  have inside : F x ∈ (T.flip y).ker := by
    change T (F x) y = 0
    rw [p,LinearMap.mem_ker.mp hy.2,map_zero,LinearMap.zero_apply]
  have eq := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr inside)
    ((A.small y yn).trans_eq (finrank_span_singleton xn).symm)
  have get (z) : ∃ c : K, c • F x = G z := by
    apply Submodule.mem_span_singleton.mp
    apply eq.ge
    change T (G z) y = 0
    rw [q,LinearMap.mem_ker.mp hy.1,map_zero,LinearMap.zero_apply]
  obtain ⟨c,hc⟩ := get x
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  apply LinearMap.ext
  intro z
  have h : T (G z) x = T (c • F z) x := by
    rw [q,← hc,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,p]
  obtain ⟨b,hb⟩ := get z
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp (line.ge (show F z ∈ F.range from ⟨_,rfl⟩))
  rw [← hb,← hd,smul_smul,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply] at h
  change c • F z = G z
  rw [← hb,← hd,smul_smul,smul_left_injective K act h]

theorem reciprocal_bound [IsAlgClosed K] (L : Submodule K (P3 K →ₗ[K] H))
    (valid : ∀ F ∈ L, Reciprocal T F) : finrank K L ≤ 1 := by
  by_contra! high
  let _ : AddCommGroup L := Submodule.addCommGroup (R:=K) _
  obtain ⟨F,fn,x,xn,z⟩ := some_singular (K:=K) (H:=L) (X:=P3 K) (Y:=H)
    L.subtype high (by rw [A.size];simp [P3])
  have n : F.val ≠ 0 := fun h => fn (Subtype.ext h)
  have smallF := A.tiny (valid _ F.property) _ xn z
  have sub : L ≤ Submodule.span K {F.val} :=
    fun _ h => A.dependent (valid _ F.property) (valid _ h) n smallF
  exact high.not_ge ((Submodule.finrank_mono sub).trans_eq (finrank_span_singleton n))

end Triple

end
end Length39.Four.Chart
