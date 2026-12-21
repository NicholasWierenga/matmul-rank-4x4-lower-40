module

public import RawScreen

@[expose] public section

/-! The chart-independent screening criterion follows from one
good evaluation. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable {t : V K}

omit [Fintype I] in
theorem project_in (t : V K) (hf : f ⬝ᵥ r = 0) : rowProject t f r = (t ⬝ᵥ f) • r := by
  change (t ⬝ᵥ f) • r - (f ⬝ᵥ r) • t = _
  rw [hf,zero_smul,sub_zero]

omit [Fintype I] in
theorem project_zero (t f : V K) : rowProject t f t = 0 := by
  change (t ⬝ᵥ f) • t - (f ⬝ᵥ t) • t = _
  rw [dotProduct_comm,sub_self]

namespace Located
variable (D : Located a η f)

theorem lift_all (fn : f ≠ 0) (z : Z3 (a.rescale D.h) η D.J) :
    ∃ x ∈ atZ a η f, ∀ v : P3 K, second (a.rescale D.h) η D.J z v =
      block a η x (v ᵥ* D.J) := by
  obtain ⟨x,hx⟩ := (coordinateScale D.h).surjective z.val
  have mem : x ∈ atZ a η f := by
    rw [← mem_rescaled _ _ D.h,hx,atZ_chart _ _ _ fn D.J D.R D.rd.core.hR D.rd.hf]
    exact z.property
  have e : z = changeWords _ _ _ _ _ _ fn D.rd ⟨x,mem⟩ := Subtype.ext hx.symm
  exact ⟨x,mem,fun v => by rw [e,block_chart]⟩

theorem observe (fn : f ≠ 0) (tn : t ⬝ᵥ f ≠ 0) :
    observable (X:=NullRows D.row t) (Y:=AlternatingTarget K) (projectedTest a η t) (screen a η D.row t) f := by
  intro X h
  rw [projected_ker _ _ _ _ tn] at h
  let T := X.val.comp D.J.vecMulLinear
  have member : T ∈ JJ (a.rescale D.h) η D.J := by
    intro z v w
    obtain ⟨x,hx,b⟩ := D.lift_all fn z
    have base : anti a η t f X.val x = 0 := LinearMap.mem_ker.mp (h hx)
    have eq := DFunLike.congr_fun (DFunLike.congr_fun base (w ᵥ* D.J)) (v ᵥ* D.J)
    rw [anti_apply,project_in t (D.orth _),project_in t (D.orth _),map_smul,map_smul,
      vecMul_smul,vecMul_smul,← smul_sub] at eq
    apply Subtype.ext
    change X.val (w ᵥ* D.J) ᵥ* second (a.rescale D.h) η D.J z v =
      X.val (v ᵥ* D.J) ᵥ* second (a.rescale D.h) η D.J z w
    rw [b,b]
    exact sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left tn)
  have zero : (⟨T,member⟩ : JJ (a.rescale D.h) η D.J) = 0 :=
    D.c.test.1 ((show jRows _ _ _ D.u ⟨T,member⟩ = 0 from X.property.1).trans
      (map_zero _).symm)
  apply Subtype.ext
  apply LinearMap.ext
  intro p
  obtain ⟨v,hv⟩ := D.charts (rowProject t f p)
    (show rowProject t f p ∈ coordinateHyperplane f by rw [← row_range t f tn];exact ⟨p,rfl⟩)
  have he : X.val (rowProject t f p) = 0 := by
    rw [← hv]
    exact DFunLike.congr_fun (congrArg Subtype.val zero) v
  change X.val ((t ⬝ᵥ f) • p - (f ⬝ᵥ p) • t) = 0 at he
  rw [map_sub,map_smul,map_smul,show X.val t = 0 from X.property.2,smul_zero,sub_zero] at he
  exact (smul_eq_zero.mp he).resolve_left tn

end Located
end
end Five39
