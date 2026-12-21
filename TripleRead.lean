module

public import NoGlobal

@[expose] public section

/-! Work on a three-dimensional coordinate space for all values of
the full responses. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

structure TripleRead (a : Square K I) (η r : V K) (S : Set (V K)) where
  root : Anchor a η r S
  Q : V K →ₗ[K] V K →ₗ[K] P3 K
  showQ : P3 K →ₗ[K] FullOutput a η
  inj : Function.Injective showQ
  out : ∀ v x, showQ (Q v x) = response a η v x
  σ : P3 K →ₗ[K] V K
  lift : ∀ x, Q r (σ x) = x
  l : V K
  ln : l ≠ 0
  ker : (Q r).ker = Submodule.span K {l}

def threeEquiv (X : Type*) [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (d : finrank K X = 3) : X ≃ₗ[K] P3 K :=
  LinearEquiv.ofFinrankEq X (P3 K) (by rw [d];simp [P3])

theorem read_three [IsAlgClosed K] (A : Anchor a η r S) : Nonempty (TripleRead a η r S) := by
  let B := (response a η r).range
  let E : B ≃ₗ[K] P3 K := threeEquiv (K:=K) B A.response3
  let W := B.subtype.comp E.symm.toLinearMap
  have inj : Function.Injective W := fun _ _ e => E.symm.injective (Subtype.ext e)
  let F : V K →ₗ[K] V K →ₗ[K] B :=
    { toFun := fun v => (response a η v).codRestrict B (fun x => A.cap v ⟨x,rfl⟩)
      map_add' := by
        intro v w
        apply LinearMap.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun (map_add (response a η) v w) x)
      map_smul' := by
        intro t v
        apply LinearMap.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun (map_smul (response a η) t v) x) }
  let Q : V K →ₗ[K] V K →ₗ[K] P3 K :=
    { toFun := fun v => E.toLinearMap.comp (F v)
      map_add' := by intro v w;rw [map_add,LinearMap.comp_add]
      map_smul' := by intro c v;rw [map_smul,LinearMap.comp_smul];rfl }
  have out (v x : V K) : W (Q v x) = response a η v x :=
    congrArg Subtype.val (E.symm_apply_apply (F v x))
  have onto : Function.Surjective (Q r) := by
    intro y
    obtain ⟨x,hx⟩ := (E.symm y).property
    exact ⟨x,inj ((out r x).trans hx)⟩
  obtain ⟨σ,hσ⟩ := (Q r).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have d := (Q r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,show finrank K (V K) = 4 by simp [V],
    show finrank K (P3 K) = 3 by simp [P3]] at d
  have ne : (Q r).ker ≠ ⊥ := fun e => by rw [e,finrank_bot] at d;contradiction
  obtain ⟨l,hl,ln⟩ := (Q r).ker.ne_bot_iff.mp ne
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hl)
    (by rw [finrank_span_singleton ln];omega)
  exact ⟨⟨A,Q,W,inj,out,σ,fun x => DFunLike.congr_fun hσ x,l,ln,eq.symm⟩⟩

namespace TripleRead
variable (T : TripleRead a η r S)

def d : V K →ₗ[K] P3 K := T.Q.flip T.l
def E : V K →ₗ[K] End K (P3 K) where
  toFun x := (T.Q x).comp T.σ
  map_add' := by intro x y;rw [map_add,LinearMap.add_comp]
  map_smul' := by intro c x;rw [map_smul,LinearMap.smul_comp];rfl

theorem unit : T.d r = 0 := by
  change T.l ∈ (T.Q r).ker
  rw [T.ker]
  exact Submodule.subset_span (Set.mem_singleton _)

theorem act (D : Located a η f) (e : D.row = r) (v : V K) (hv : f ⬝ᵥ v = 0) (x : V K) :
    T.Q r (D.ops v x) = T.Q v x := by
  apply T.inj
  rw [T.out,T.out,← e,D.seen _ hv]

theorem rank [IsAlgClosed K] (v : V K) (vn : v ≠ 0) : 2 ≤ finrank K (T.Q v).range := by
  have eq : (T.Q v).ker = (response a η v).ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,← T.out]
    exact ⟨fun h => by rw [h,map_zero],fun h => T.inj (h.trans (map_zero _).symm)⟩
  have h := (T.Q v).finrank_range_add_finrank_ker
  have k := (response a η v).finrank_range_add_finrank_ker
  rw [eq] at h
  have low := T.root.rank _ vn
  omega

theorem adjust (x : V K) : ∃ c : K, T.σ (T.Q r x) + c • T.l = x := by
  have h : x - T.σ (T.Q r x) ∈ (T.Q r).ker := by
    rw [LinearMap.mem_ker,map_sub,T.lift,sub_self]
  rw [T.ker,Submodule.mem_span_singleton] at h
  obtain ⟨c,hc⟩ := h
  exact ⟨c,by rw [hc,add_sub_cancel]⟩

end TripleRead
end
end Five39
