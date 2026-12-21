module

public import MovingFrame
public import Track

@[expose] public section

/-! Polynomial coordinates of the normalized frame transition. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]


omit [Fintype I] in
theorem columns_track {n : ℕ} {f g h : K → Three K} {x y z : Three K}
    (hx : vectorTrack n f x) (hy : vectorTrack n g y) (hz : vectorTrack n h z) :
    matrixTrack n (fun t => cols (f t) (g t) (h t)) (cols x y z) := by
  intro i j
  fin_cases j
  · exact hx i
  · exact hy i
  · exact hz i

omit [Fintype I] in
theorem vector_scalar_track {n m : ℕ} {f : K → K} {g : K → Three K} {a : K} {x : Three K}
    (ha : track n f a) (hx : vectorTrack m g x) :
    vectorTrack (n+m) (fun t => (f t) • g t) (a • x) := fun i => ha.mul (hx i)

omit [Fintype I] in
theorem frame_track (u v : I → Three K) (i j k l : I) :
    matrixTrack 4 (fun t => frameFor (interpolateRows u v t) i j k l)
      (frameFor v i j k l) := by
  have e (a : I) : vectorTrack 1 (fun t => interpolateRows u v t a) (v a) :=
    fun r => track.affine _ _
  have s (a b c d : I) := vector_scalar_track (columns_track (e a) (e b) (e c)).det (e d)
  exact columns_track (s l j k i) (s i l k j) (s i j l k)

structure Pencil (u v : I → Three K) (S : Set I) (n : ℕ) (T : K → Square3 K) : Prop where
  top : ∃ A : Square3 K, A.det ≠ 0 ∧ matrixTrack n T A
  base : ∃ c : K, c ≠ 0 ∧ T 0 = c • 1
  motion : ∃ W : Set K, W.Infinite ∧ ∀ t ∈ W, ∀ i ∈ S,
    ∃ r : K, T t *ᵥ u i = r • (u i + t • v i)

theorem frame_pencil (u v : I → Three K) (S : Set I) (hs : 4 ≤ S.ncard)
    (hu : triples u) (hv : triples v) (W : Set K) (hw : W.Infinite)
    (rel : ∀ t ∈ W, relates u (interpolateRows u v t) S) :
    ∃ T : K → Square3 K, Pencil u v S 4 T := by
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,ik,jk,li,lj,lk⟩ := select_four S hs
  have du := frameFor_nz u hu i j k l ij ik jk li lj lk
  have dv := frameFor_nz v hv i j k l ij ik jk li lj lk
  let D := (frameFor u i j k l)⁻¹
  have inv : frameFor u i j k l * D = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr du)
  have dn : D.det ≠ 0 := by
    have h := congrArg Matrix.det inv
    rw [det_mul,det_one] at h
    exact fun e => zero_ne_one (by rw [← h,e,mul_zero])
  let T := fun t => frameFor (interpolateRows u v t) i j k l * D
  refine ⟨T,⟨_,?_,(frame_track u v i j k l).mulRight D⟩,⟨1,one_ne_zero,?_⟩,⟨W,hw,?_⟩⟩
  · rw [det_mul]
    exact mul_ne_zero dv dn
  · have e : interpolateRows u v 0 = u := by funext x; simp [interpolateRows]
    change frameFor (interpolateRows u v 0) i j k l * D = _
    rw [e,one_smul,inv]
  · intro t ht m hm
    obtain ⟨r,_,e⟩ := move_on _ _ _ _ _ _ _ hi hj hk hl du (rel t ht) m hm
    exact ⟨r,e⟩

end
end Rank39
