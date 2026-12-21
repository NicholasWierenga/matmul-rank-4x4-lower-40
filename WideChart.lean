module

public import SamePoint

@[expose] public section

/-! A generic chart has no rank-two row whenever the full
conductor has dimension at least six. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable {n : ℕ}
theorem avoid_low [Infinite K] (G : Window a η S n) (six : finrank K (fullZ a η) = 6) :
    ∃ f ∈ S, ∀ x ∈ lowRows a η, f ⬝ᵥ x ≠ 0 := by
  let R := Set.range (assign a η)
  have ff : Finite R := (finite_assign G.prep six).to_subtype
  choose v hv using fun z : R => z.property
  let U := fun z : R => {f : V K | (v z).val ⬝ᵥ f ≠ 0}
  have op (z : R) : OpenLine K (U z) := outside_open (coordinateHyperplane (v z).val)
  have ne (z : R) : (U z).Nonempty := by
    obtain ⟨f,hf⟩ := exists_dotProduct_eq_one _ (v z).property.1
    exact ⟨f,by change (v z).val ⬝ᵥ f ≠ 0;rw [dotProduct_comm,hf];exact one_ne_zero⟩
  obtain ⟨T,ot,nt,all⟩ := finite_inter U op ne
  obtain ⟨f,hf,ht⟩ := meet_open S T G.line ot G.live nt
  refine ⟨f,hf,?_⟩
  intro x hx zero
  let y : lowRows a η := ⟨x,hx⟩
  let z : R := ⟨assign a η y,⟨y,rfl⟩⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (same_point G.prep six (v z) y (hv z))
  apply all f ht z
  rw [← hc,smul_dotProduct,dotProduct_comm]
  exact congrArg (fun t : K => c • t) zero |>.trans (smul_zero _)

theorem cap_ker (prep : Prepared a η) (many : 7 ≤ finrank K (fullZ a η))
    (v : V K) (vn : v ≠ 0) : finrank K (response a η v).ker ≤ 1 := by
  let T := ((block a η).flip v).domRestrict (fullZ a η)
  have inj : Function.Injective T := by
    intro z w e
    apply sub_eq_zero.mp
    have he : realize a η (z-w) v = 0 :=
      show T (z-w) = 0 by rw [map_sub,e,sub_self]
    have prod := beta_realize a η (z-w) v
    rw [he,map_zero] at prod
    have hm := conductor_le_of_one_mem (B0 a η) _ prep.h1 (z-w).property
    have h0 : words a η v ≠ 0 :=
      fun h => vn (words_injective _ _ prep.hη (h.trans (map_zero _).symm))
    exact Subtype.ext ((prep.hnz _ (words_mem a η v) _ hm prod.symm).resolve_left h0)
  have cap := image_bound (Z:=fullZ a η) prep.hη T inj
    (fun z => realize_mem a η z v) (response a η v).ker
    (fun z _ hs => DFunLike.congr_fun (LinearMap.mem_ker.mp hs) z)
  omega

theorem chart_cap [Infinite K] (G : Window a η S n) (many : 6 ≤ finrank K (fullZ a η)) :
    ∃ f ∈ S, ∀ v : V K, v ≠ 0 → f ⬝ᵥ v = 0 → finrank K (response a η v).ker ≤ 1 := by
  rcases many.eq_or_lt with e|lt
  · obtain ⟨f,hf,h⟩ := avoid_low G e.symm
    exact ⟨f,hf,fun v vn hv => by by_contra! bad;exact h v ⟨vn,bad⟩ hv⟩
  obtain ⟨f,hf⟩ := G.live
  exact ⟨f,hf,fun v vn _ => cap_ker G.prep lt v vn⟩

def HighRows (a : Square K I) (η : V K) (J : Chart K) : Prop :=
  ∀ u, u ≠ 0 → finrank K (blocked (family a η J) u) ≤ 1

theorem wide_chart [Infinite K] (G : Window a η S n) (many : 6 ≤ finrank K (fullZ a η)) :
    ∃ f ∈ S, ∃ c : I → Kˣ, ∃ J R, Ready (a.rescale c) η J R f ∧
      safeAmple (pts (a.rescale c) η) J ∧ finrank K (Z3 (a.rescale c) η J) = n ∧
      HighRows (a.rescale c) η J := by
  obtain ⟨f,hf,cap⟩ := chart_cap G many
  obtain ⟨fn,c,J,R,_,rd,safe⟩ := G.center _ hf
  refine ⟨f,hf,c,J,R,rd,safe,(projected_dimension _ _ _ _ _ _ rd fn).trans (G.dim _ hf),?_⟩
  intro u un
  have vn : u ᵥ* J ≠ 0 := fun h => un (rows_inj _ _ rd.core.hR (h.trans J.vecMulLinear.map_zero.symm))
  have hv : f ⬝ᵥ (u ᵥ* J) = 0 := by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
  apply le_trans _ (cap _ vn hv)
  apply Submodule.finrank_mono
  intro x hx
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  have e := congrArg Subtype.val (mem_blocked.mp hx (embed a η c J z))
  change x ᵥ* second (a.rescale c) η J (embed a η c J z) u = 0 at e
  rw [compare_realize] at e
  exact e

end
end High39
#print axioms High39.wide_chart
