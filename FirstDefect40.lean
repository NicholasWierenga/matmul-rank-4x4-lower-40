module

public import RichFlags40
public import ScaleFirst40
public import DualFirst40

@[expose] public section

/-! First-conductor defects before choosing a normalizing row. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace FirstFlags
open High39.Growth

abbrev outputs (a : Square K I) := a.toCoefficients.gamma.range
abbrev QuotOut (a : Square K I) := (I → K) ⧸ outputs a
variable {v : V K}

def diff (a : Square K I) (η : V K) :
    (I → K) →ₗ[K] V K →ₗ[K] QuotOut a where
  toFun z := (outputs a).mkQ.comp ((LinearMap.mulRight K z).comp (words a η))
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro u
    change (outputs a).mkQ (words a η u * (x+y)) =
      (outputs a).mkQ (words a η u * x) + (outputs a).mkQ (words a η u * y)
    rw [mul_add,map_add]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro u
    change (outputs a).mkQ (words a η u * (c • x)) =
      c • (outputs a).mkQ (words a η u * x)
    rw [mul_smul_comm,map_smul]

theorem diff_ker (hn : η ≠ 0) : (diff a η).ker = Rank344.D a η := by
  ext z
  rw [LinearMap.mem_ker,Rank344.D,mem_conductor]
  constructor
  · rintro h _ ⟨A,hA,rfl⟩
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hn ⟨A,hA⟩
    rw [← show (hyperplaneInput η u).val = A from congrArg Subtype.val hu]
    exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun h u)
  exact fun h => LinearMap.ext fun u =>
    (Submodule.Quotient.mk_eq_zero _).mpr (h _ (words_mem a η u))

theorem diff_fibre (c : I → Kˣ) (fn : f ≠ 0) (rd : Ready (a.rescale c) η J R f) :
    D3 (a.rescale c) η J = (fibre (diff a η) f).map (Small.twoScales c).toLinearMap := by
  have ne : outputs (a.rescale c) = (outputs a).map (coordinateScale c).toLinearMap :=
    a.toCoefficients.range_gamma_rescale c
  have e (v : P3 K) : word (a.rescale c) η J v =
      (coordinateScale c).symm (words a η (v ᵥ* J)) := by
    change (a.toCoefficients.rescale c).alpha _ = _
    rw [Coefficients.alpha_rescale]
    rfl
  ext z
  obtain ⟨x,rfl⟩ := (Small.twoScales c).surjective z
  change Small.twoScales c x ∈ conductor (outputs (a.rescale c)) (M3 (a.rescale c) η J) ↔ _
  rw [mem_conductor,ne]
  constructor
  · intro h
    refine ⟨x,?_,rfl⟩
    intro u hu
    obtain ⟨w,hw⟩ := (chart_image f fn J R rd.core.hR rd.hf).ge (show u ∈ coordinateHyperplane f from hu)
    obtain ⟨y,hy,eq⟩ := h _ ⟨w,rfl⟩
    rw [e,Small.scaled_mul,← show u = w ᵥ* J from hw.symm] at eq
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (show words a η u * x ∈ outputs a from (coordinateScale c).injective eq ▸ hy)
  rintro ⟨y,hy,ey⟩ _ ⟨w,rfl⟩
  have yx : y = x := (Small.twoScales c).injective ey
  subst y
  rw [e,Small.scaled_mul]
  exact ⟨_,(Submodule.Quotient.mk_eq_zero (outputs a)).mp
    (hy (w ᵥ* J) (by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero])),rfl⟩

theorem uniform_first [Infinite K] (A : Data a η S n)
    (zero : finrank K (Rank344.D a η) = 0)
    (high : ∀ f ∈ S, 5 ≤ finrank K (fibre (diff a η) f)) :
    ∃ W v m, OpenLine K W ∧ W.Nonempty ∧ Rich (diff a η) v W m := by
  classical
  let Q := diff a η
  obtain ⟨f,hf⟩ := A.win.live
  have ex : ∃ n : ℕ, ∃ v ∈ S, finrank K (fibre Q v) = n := ⟨_,f,hf,rfl⟩
  let m := Nat.find ex
  obtain ⟨y,hy,dy⟩ := Nat.find_spec ex
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ (A.win.center y hy).1
  let T := {v : V K | r ⬝ᵥ v ≠ 0}
  let U := {v : V K | finrank K (wedge Q r v).ker ≤ m}
  have rn : r ⬝ᵥ y ≠ 0 := by rw [hr];exact one_ne_zero
  have uo : OpenLine K U := kernel_open _ _
  have to' : OpenLine K T := outside_open (coordinateHyperplane r)
  let W := S ∩ T ∩ U
  have op : OpenLine K W := (A.win.line.inter to').inter uo
  have good (v) (hv : v ∈ T) : v ⬝ᵥ r ≠ 0 := by rw [dotProduct_comm];exact hv
  refine ⟨W,r,m,op,⟨y,⟨hy,rn⟩,?_⟩,fun x hx g _ => op x hx g,fun v hv => good v hv.1.2,
    ?_,?_,(high y hy).trans_eq dy⟩
  · change finrank K (wedge Q r y).ker ≤ m
    rw [wedge_ker _ _ _ (good y rn)]
    exact dy.le
  · intro v hv
    have hi : finrank K (wedge Q r v).ker ≤ m := hv.2
    rw [wedge_ker _ _ _ (good _ hv.1.2)] at hi
    exact le_antisymm hi (Nat.find_min' ex ⟨v,hv.1.1,rfl⟩)
  rw [diff_ker A.win.prep.hη,zero]

end FirstFlags
end
end Length39
#print axioms Length39.FirstFlags.uniform_first
#print axioms Length39.FirstFlags.diff_fibre
