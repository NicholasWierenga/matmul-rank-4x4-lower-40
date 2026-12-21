module

public import ExactSeven39

@[expose] public section

/-! At seven full dimensions, some good center admits no blocked
plane. Every first-conductor pencil vanishes on that chart. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Planes

theorem small_full39 [IsAlgClosed K] (G : Window a η S n) (hr : Fintype.card I = 39)
    (many : 7 ≤ finrank K (fullZ a η)) : Small (response a η) := by
  obtain ⟨f,hf⟩ := G.live
  obtain ⟨_,c,J,R,_,rd,_⟩ := G.center _ hf
  let B := a.rescale c
  have big : 7 ≤ finrank K (fullZ B η) := by
    unfold B
    rw [full_dim_rescale a η G.prep.hη c];exact many
  let _ : AddCommGroup (planeValues B η) := Submodule.addCommGroup (R:=K) (M:=FullOutput B η) _
  have good := small_if_four (K:=K) (Y:=planeValues B η) (normalizedRead B η)
    (span_at_seven rd hr big).le (fun v vn => by rw [normal_kernel];exact cap_ker (as_prepared rd) big v vn)
  intro b bn
  have sub : lineOf (response a η) b ≤ lineOf (normalizedRead B η) b := by
    intro v hv
    change b ∈ (normalizedRead B η v).ker
    rw [normal_kernel]
    exact rescale_kernel G.prep.hη c v hv
  exact (Submodule.finrank_mono sub).trans (good b bn)

theorem free_seven [IsAlgClosed K] (G : Window a η S 7) (hr : Fintype.card I = 39)
    (many : 7 ≤ finrank K (fullZ a η)) :
    ∃ f ∈ S, ¬ HasPlane (response a η) f := by
  by_contra! all
  obtain ⟨f,hf⟩ := G.live
  exact no_pencil (K:=K) (Y:=FullOutput a η) (response a η) G.line hf
    (fun x hx => (G.center _ hx).1) (fun v vn _ => cap_ker G.prep many v vn)
    all (small_full39 G hr many)

theorem blocked_if [IsAlgClosed K] (rd : Ready a η J R f) (d : D3 a η J) (tn : pencil a η J d ≠ 0)
    (dim : finrank K (Z3 a η J) = 7) :
    ∃ b : V K, b ≠ 0 ∧ ∃ P : Submodule K (P3 K), finrank K P = 2 ∧
      ∀ u ∈ P, b ∈ blocked (family a η J) u := by
  have fr := rd.core
  have hi := rows_inj _ _ fr.hR
  let T := pencil a η J d
  obtain ⟨u,cn,v,vn,z⟩ := singular_test T tn (pencil_sym a η J fr.hη _ ⟨d,rfl⟩)
  have jointC : T u ∈ jointSymmetrizer (family a η J) :=
    joint a η J fr.hη (pencil_into a η J _ ⟨d,rfl⟩ u)
  have df : finrank K (coordinateHyperplane η) = 3 := Nat.add_right_cancel (hyper_dim _ fr.hη)
  have cap : HighRows a η J := capacity (family a η J) (family_nz a η J fr.hη hi fr.h1 fr.hnz)
    (by simp [V]) df dim.ge
  have dc := (singular_line cap jointC cn vn z).2
  have size := (T u).finrank_range_add_finrank_ker
  rw [dc,show finrank K (P3 K) = 3 by simp [P3]] at size
  obtain ⟨b,hb,bn⟩ := (T u).range.ne_bot_iff.mp (by intro h;rw [h,finrank_bot] at dc;omega)
  exact ⟨b,bn,(T u).ker,by omega,fun _ h => range_blocked jointC h hb⟩

theorem no_raw [IsAlgClosed K] (c : I → Kˣ) (fn : f ≠ 0)
    (rd : Ready (a.rescale c) η J R f) (dim : finrank K (Z3 (a.rescale c) η J) = 7)
    (free : ¬ HasPlane (response a η) f) :
    ∀ d : D3 (a.rescale c) η J, raw (a.rescale c) η J d = 0 := by
  intro d
  by_contra dn
  have tn : pencil (a.rescale c) η J d ≠ 0 := by
    intro e
    apply dn
    apply LinearMap.ext
    intro v
    apply rowLinearEquiv.injective
    rw [LinearMap.zero_apply,map_zero]
    exact DFunLike.congr_fun e v
  apply free
  obtain ⟨b,bn,P,dp,kill⟩ := blocked_if rd d tn dim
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

end
end Length39
