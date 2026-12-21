module

public import CubicTest40

@[expose] public section

/-! The quotient of dimension at most one lets us impose two
independent alternating conditions on a nonzero middle row. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}

variable {g q : K[X]}

namespace Split
variable (A : Split a η S g q)
include A


theorem read_pair (i j : ℕ) (hi : i < 3) (hj : j < 3) (h : F η)
    (r : ℕ) :
    A.rot (A.u i) (A.u j) A.w h (A.proj r) =
      (if r = i then 1 else 0 : K) • A.cross A.w (A.u j) h -
      (if r = j then 1 else 0 : K) • A.cross A.w (A.u i) h := by
  rw [rot_val,A.pu _ i hi,A.pu _ j hj,A.pw,zero_smul,sub_zero]

theorem choose_row [IsAlgClosed K] :
    ∃ h : F η, h ≠ 0 ∧ A.cross A.w (A.u 0) h = 0 ∧ A.cross A.w (A.u 1) h = 0 ∧
      A.cross A.w (A.u 2) h = 0 ∧
        ((A.rot (A.u 0) (A.u 1) A.w h = 0 ∧ A.rot (A.u 0) (A.u 2) A.w h = 0 ∧
          A.rot (A.u 1) (A.u 2) A.w h = 0) ∨ A.rot (A.u 0) (A.u 1) (A.u 2) h ∈ A.pack3.range) := by
  refine A.chain.solve (A.rot (A.u 0) (A.u 1) A.w) (A.rot (A.u 0) (A.u 2) A.w)
    (A.rot (A.u 1) (A.u 2) A.w) (A.rot (A.u 0) (A.u 1) (A.u 2))
    (A.cross A.w (A.u 0)) (A.cross A.w (A.u 1)) (A.cross A.w (A.u 2))
    (A.rot_in _ _ _) (A.rot_in _ _ _) (A.rot_in _ _ _) (A.rot_in _ _ _) ?_ ?_ ?_
  · intro h
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have d := A.read_pair 0 1 (by decide) (by decide) h 0;simp at d;exact d
    · have d := A.read_pair 0 1 (by decide) (by decide) h 1;simp at d;exact d
    have d := A.read_pair 0 1 (by decide) (by decide) h 2;simp at d;exact d
  · intro h
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have d := A.read_pair 0 2 (by decide) (by decide) h 0;simp at d;exact d
    · have d := A.read_pair 0 2 (by decide) (by decide) h 1;simp at d;exact d
    have d := A.read_pair 0 2 (by decide) (by decide) h 2;simp at d;exact d
  intro h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have d := A.read_pair 1 2 (by decide) (by decide) h 0;simp at d;exact d
  · have d := A.read_pair 1 2 (by decide) (by decide) h 1;simp at d;exact d
  have d := A.read_pair 1 2 (by decide) (by decide) h 2;simp at d;exact d

theorem on_pair {h : F η} (x y : V K)
    (hx : A.cross A.w x h = 0) (hy : A.cross A.w y h = 0)
    (zero : A.rot x y A.w h = 0) : A.cross x y h = 0 := by
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ A.wn
  have eq : A.rot x y A.w h u = 0 := DFunLike.congr_fun zero u
  rw [rot_val,hx,hy,smul_zero,smul_zero,sub_zero,zero_sub,dotProduct_comm A.w,hu,one_smul,
    neg_eq_zero] at eq
  exact eq

theorem step_val (x y : V K) (h : F η) (i : I)
    (r : V K) (wr : A.w ⬝ᵥ r = 0) (dead : words a η A.w i = 0) :
    A.slot x y h r i = 0 := by
  rw [slot_val _ _ _ _ _ wr]
  change ((x ⬝ᵥ r) • (words a η A.w i * _) - (y ⬝ᵥ r) • (words a η A.w i * _)) = 0
  rw [dead,zero_mul,zero_mul,smul_zero,smul_zero,sub_zero]

theorem off_pack (i : I) (dead : words a η A.w i = 0) {Y : Relations K I} (hy : Y ∈ A.pack3.range)
    (k : ℕ) : Y (A.proj k) i = 0 := by
  obtain ⟨⟨x,y,z⟩,rfl⟩ := hy
  change A.slot (A.u 0) (A.u 1) x (A.proj k) i +
    (A.slot (A.u 1) (A.u 2) y (A.proj k) i + A.slot (A.u 2) A.next z (A.proj k) i) = _
  rw [step_val _ _ _ _ _ _ (A.pw k) dead,step_val _ _ _ _ _ _ (A.pw k) dead,
    step_val _ _ _ _ _ _ (A.pw k) dead,add_zero,add_zero]

theorem active_word {h : F η} (x y : V K)
    (hx : A.cross A.w x h = 0) (hy : A.cross A.w y h = 0)
    (i : I) (live : words a η A.w i ≠ 0) : A.cross x y h i = 0 := by
  apply mul_left_cancel₀ live
  rw [cross_val,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,mul_zero]
  have step (u : V K) (hu : A.cross A.w u h = 0) :
      words a η A.w i * col a (A.T u) h.val i =
        words a η u i * col a (A.T A.w) h.val i := by
    rw [cross_val] at hu
    exact congrFun (sub_eq_zero.mp hu) i
  rw [mul_sub,mul_left_comm,step y hy,mul_left_comm (words a η A.w i),step x hx,mul_left_comm,
    sub_self]

theorem off_all {h : F η} (p : A.rot (A.u 0) (A.u 1) (A.u 2) h ∈ A.pack3.range)
    (i : I) (dead : words a η A.w i = 0) :
    A.cross (A.u 0) (A.u 1) h i = 0 ∧ A.cross (A.u 0) (A.u 2) h i = 0 ∧
    A.cross (A.u 1) (A.u 2) h i = 0 := by
  have law := A.off_pack i dead p
  have a0 := law 0
  have a1 := law 1
  have a2 := law 2
  simp only [rot_val,A.pu _ 0 (by decide),A.pu _ 1 (by decide),A.pu _ 2 (by decide)] at a0 a1 a2
  rw [A.skew (A.u 2) (A.u 1)] at a0
  rw [A.skew (A.u 2) (A.u 0)] at a1
  simp at a0 a1 a2
  exact ⟨a2,a1,a0⟩

theorem special [IsAlgClosed K] :
    ∃ h : F η, h ≠ 0 ∧ A.cross A.w (A.u 0) h = 0 ∧ A.cross A.w (A.u 1) h = 0 ∧
      A.cross A.w (A.u 2) h = 0 ∧ A.cross (A.u 0) (A.u 1) h = 0 ∧
      A.cross (A.u 0) (A.u 2) h = 0 ∧ A.cross (A.u 1) (A.u 2) h = 0 := by
  obtain ⟨h,hn,x,y,z,alt⟩ := A.choose_row
  refine ⟨h,hn,x,y,z,?_⟩
  rcases alt with ⟨p,q,r⟩|p
  · exact ⟨A.on_pair _ _ x y p,A.on_pair _ _ x z q,A.on_pair _ _ y z r⟩
  refine ⟨?_,?_,?_⟩
  · funext i
    by_cases dead : words a η A.w i = 0
    · exact (A.off_all p i dead).1
    exact A.active_word _ _ x y i dead
  · funext i
    by_cases dead : words a η A.w i = 0
    · exact (A.off_all p i dead).2.1
    exact A.active_word _ _ x z i dead
  funext i
  by_cases dead : words a η A.w i = 0
  · exact (A.off_all p i dead).2.2
  exact A.active_word _ _ y z i dead


end Split

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Split.special
