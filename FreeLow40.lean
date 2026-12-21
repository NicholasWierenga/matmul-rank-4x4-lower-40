module

public import PencilSix40
public import DualLarge40
public import SixFour40

@[expose] public section

/-! If the full dual stays below 26, then every full response system
has a nonzero row with at least two independent blocked values. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

theorem wide_blocked [IsAlgClosed K] (rd : Ready a η J R f) (d : D3 a η J) (tn : pencil a η J d ≠ 0)
    (cap : HighRows a η J) :
    ∃ b : V K, b ≠ 0 ∧ ∃ P : Submodule K (P3 K), finrank K P = 2 ∧
      ∀ u ∈ P, b ∈ blocked (family a η J) u := by
  have fr := rd.core
  let T := pencil a η J d
  obtain ⟨u,cn,v,vn,z⟩ := singular_test T tn (pencil_sym a η J fr.hη _ ⟨d,rfl⟩)
  have jointC : T u ∈ jointSymmetrizer (family a η J) :=
    joint a η J fr.hη (pencil_into a η J _ ⟨d,rfl⟩ u)
  have dc := (singular_line cap jointC cn vn z).2
  have size := (T u).finrank_range_add_finrank_ker
  rw [dc,show finrank K (P3 K) = 3 by simp [P3]] at size
  obtain ⟨b,hb,bn⟩ := (T u).range.ne_bot_iff.mp (by intro h;rw [h,finrank_bot] at dc;omega)
  exact ⟨b,bn,(T u).ker,by omega,fun _ h => range_blocked jointC h hb⟩


theorem no_first_on_free [IsAlgClosed K] (c : I → Kˣ) (fn : f ≠ 0)
    (rd : Ready (a.rescale c) η J R f) (hr : Fintype.card I = 39)
    (rect : RectBound K 3 33) (dim : finrank K (Z3 (a.rescale c) η J) ≤ 6)
    (wide : RegularAt a η f) (free : ¬ HasPlane (response a η) f) :
    finrank K (D3 (a.rescale c) η J) = 0 := by
  have cap : HighRows (a.rescale c) η J := by
    intro u un
    have vn : u ᵥ* J ≠ 0 := fun h => un (rows_inj _ _ rd.core.hR (h.trans J.vecMulLinear.map_zero.symm))
    have hv : f ⬝ᵥ (u ᵥ* J) = 0 := by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
    apply le_trans _ (wide _ vn hv)
    apply Submodule.finrank_mono
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    have e := congrArg Subtype.val (mem_blocked.mp hx (embed a η c J z))
    change x ᵥ* second (a.rescale c) η J (embed a η c J z) u = 0 at e
    rw [compare_realize] at e
    exact e

  by_contra! bad
  let _ : Nontrivial (D3 (a.rescale c) η J) := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero bad)
  obtain ⟨d,dn⟩ := exists_ne (0 : D3 (a.rescale c) η J)
  have tn : pencil (a.rescale c) η J d ≠ 0 :=
    fun e => dn (Small.pencil_faithful_six rect rd hr dim (e.trans (map_zero _).symm))
  apply free
  obtain ⟨b,bn,P,dp,kill⟩ := wide_blocked rd d tn cap
  have sub : P.map J.vecMulLinear ≤ inside (response a η) f b := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨?_,?_⟩
    · rw [← chart_image f fn J R rd.core.hR rd.hf]
      exact ⟨u,rfl⟩
    change response a η (u ᵥ* J) b = 0
    apply LinearMap.ext
    intro z
    have h := congrArg Subtype.val (mem_blocked.mp (kill u hu) (embed a η c J z))
    change b ᵥ* second (a.rescale c) η J (embed a η c J z) u = 0 at h
    rw [compare_realize] at h
    exact h
  have lo := Submodule.finrank_mono sub
  rw [← (Submodule.equivMapOfInjective _ (rows_inj _ _ rd.core.hR) _).finrank_eq,dp] at lo
  exact ⟨b,bn,lo⟩


theorem low_has_exception [IsAlgClosed K] (A : Data a η S n) (rect : RectBound K 3 33)
    (low : finrank K (dualTest a η).range ≤ 25)
    (cap : ∀ v : V K, v ≠ 0 → finrank K (response a η v).ker ≤ 1) : False := by
  obtain ⟨w,wn⟩ := exists_ne (0 : V K)
  have d := below_five A.win A.size low w (cap w wn)
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  have good := small_if_four (K:=K) (Y:=planeValues a η) (normalizedRead a η)
    d (fun v vn => by rw [normal_kernel];exact cap v vn)
  have sm : High39.Planes.Small (response a η) := by
    intro b bn
    have sub : lineOf (response a η) b ≤ lineOf (normalizedRead a η) b := by
      intro v hv
      change b ∈ (normalizedRead a η v).ker
      rw [normal_kernel]
      exact hv
    exact (Submodule.finrank_mono sub).trans (good b bn)
  obtain ⟨g,hg⟩ := A.win.live
  refine no_pencil (K:=K) (Y:=FullOutput a η) (response a η) A.win.line hg
    (fun x hx => (A.win.center _ hx).1) (fun v vn _ => cap v vn) ?_ sm
  intro f hf
  by_contra free
  obtain ⟨fn,c,J,R,_,rd,_⟩ := A.win.center f hf
  have sz := ((projected_dimension _ _ _ _ _ _ rd fn).trans (A.win.dim f hf)).le.trans A.six
  have hi := DualGrowth.dual_twenty_six rd A.size
    (no_first_on_free c fn rd A.size rect sz (fun v vn _ => cap v vn) free)
  rw [same_dual] at hi
  omega

end
end Length39
#print axioms Length39.low_has_exception
