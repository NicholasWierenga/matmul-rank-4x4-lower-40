module

public import DualEmbedding

@[expose] public section

/-! Testing at the unit and a nonzero middle row uses four
dimensions of the dual physical span. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

def readAt (r b : V K) : Double K →ₗ[K] V K :=
  (LinearMap.applyₗ b).comp (LinearMap.applyₗ r)

abbrev inactive (a : Square K I) (η r b : V K) :=
  (dualTest a η).range ⊓ (readAt r b).ker

theorem inactive_upper (hη : η ≠ 0) (hr : Fintype.card I = 38)
    (one : words a η r = 1) {b : V K} (bn : b ≠ 0) :
    finrank K (inactive a η r b) ≤ 22 := by
  let W := (dualTest a η).range
  let T := (readAt r b).domRestrict W
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ bn
  obtain ⟨y,hy⟩ := diagonal_mem (a:=a) hη g
  have onto : Function.Surjective T := by
    intro v
    refine ⟨⟨_,⟨words a η v * y,rfl⟩⟩,?_⟩
    have e : dualTest a η (words a η v * y) r = dualTest a η y v := by
      change rowLinearEquiv (gammaOut a (words a η r * (words a η v * y))) =
        rowLinearEquiv (gammaOut a (words a η v * y))
      rw [one,one_mul]
    change dualTest a η (words a η v * y) r b = _
    rw [e,hy]
    exact (congrArg (fun t : K => t • v) hg).trans (one_smul K v)
  have eq : T.ker.map W.subtype = inactive a η r b := by
    ext Q
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.property,hq⟩
    · rintro ⟨h,k⟩
      exact ⟨⟨Q,h⟩,k,rfl⟩
  let _ : AddCommGroup W := Submodule.addCommGroup (R:=K) (M:=Double K) W
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=W) (V₂:=V K) T
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,show finrank K (V K) = 4 by simp [V],
    ← Submodule.finrank_map_subtype_eq W T.ker,eq] at d
  have h : finrank K W ≤ 26 := dual_upper hη hr
  omega

def Entire (a : Square K I) (η b : V K) : Prop :=
  ∀ v, response a η v b = 0

variable {b : V K}
theorem silent_probes (kill : Entire a η b) (r : V K) :
    (probes a η).range ≤ inactive a η r b := by
  apply le_inf probes_sub
  rintro _ ⟨R,rfl⟩
  change R (normalizedRead a η r b) = 0
  rw [show normalizedRead a η r b = 0 from Subtype.ext (kill r),map_zero]

theorem probe_size :
    finrank K (probes a η).range = 4 * finrank K (planeValues a η) := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  rw [LinearMap.finrank_range_of_inj probes_inj,Module.finrank_linearMap,
    show finrank K (V K) = 4 by simp [V],mul_comm]

theorem five_bound (hη : η ≠ 0) (hr : Fintype.card I = 38)
    (one : words a η r = 1) (bn : b ≠ 0) (kill : Entire a η b) :
    finrank K (planeValues a η) ≤ 5 := by
  have h := (Submodule.finrank_mono (silent_probes kill r)).trans (inactive_upper hη hr one bn)
  rw [probe_size] at h
  omega

end
end High39
