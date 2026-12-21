module

public import FourPoints344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


namespace Chart
variable (c : Chart a η)

def combo (x y : K) : Three K →ₗ[K] V K := x • c.B' - y • c.A
def left (x y : K) := x • c.t.q - y • c.t.p
def right (x y : K) := x • c.t.r - y • c.t.q

theorem sides (x y : K) :
    c.A (c.left x y) = c.combo x y c.t.p ∧ c.B' (c.left x y) = c.combo x y c.t.q ∧
    c.A (c.right x y) = c.combo x y c.t.q ∧ c.B' (c.right x y) = c.combo x y c.t.r := by
  simp only [left,right,combo,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,A,B',
    c.fst,c.snd,and_self]

theorem dot (g : V K) (u : Three K) (i : I) :
    c.d g u i = c.X i * (g ⬝ᵥ (a.V i *ᵥ c.B' u)) - c.Y i * (g ⬝ᵥ (a.V i *ᵥ c.A u)) ∧
    c.e g u i = c.Y i * (g ⬝ᵥ (a.V i *ᵥ c.B' u)) - c.Z' i * (g ⬝ᵥ (a.V i *ᵥ c.A u)) := by
  simp only [d_eq,e_eq,Pi.sub_apply,Pi.mul_apply,read_eq,and_self]

theorem no_sides (x y : K) (nz : ¬(x = 0 ∧ y = 0))
    (zero : ∀ g : coordinateHyperplane η,
      c.d g.val (c.left x y) = 0 ∧ c.e g.val (c.left x y) = 0 ∧ c.d g.val (c.right x y) = 0) :
    False := by
  let T := c.combo x y
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    exact by_contra fun vn => nz (c.ab _ vn x y hv)
  have sub (i : I) (u : Three K) (hu : labelForm a η i u = 0) :
      a.V i *ᵥ T u ∈ Submodule.span K {η} := by
    apply pair_span
    intro g
    let f := (dotProductBilin K K g.val).comp ((a.V i).mulVecLin.comp T)
    obtain ⟨l,m,n⟩ := zero g
    obtain ⟨a1,a2,a3,a4⟩ := c.sides x y
    have s := (c.dot g.val (c.left x y) i).1
    have t := (c.dot g.val (c.left x y) i).2
    have r := (c.dot g.val (c.right x y) i).1
    rw [l,a1,a2] at s
    rw [m,a1,a2] at t
    rw [n,a3,a4] at r
    have q : c.X i * f c.t.q = c.Y i * f c.t.p := sub_eq_zero.mp s.symm
    have w : c.X i * f c.t.r = c.Z' i * f c.t.p :=
      (sub_eq_zero.mp r.symm).trans (sub_eq_zero.mp t.symm)
    have id (v : Three K) : c.X i * f v = rectWord a η v i * f c.t.p := by
      obtain ⟨b,d,e,rfl⟩ := c.t.span v
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      simp only [X,Y,Z'] at q w ⊢
      linear_combination d * q + e * w
    change f u = 0
    apply mul_left_cancel₀ (c.live i)
    change c.X i * _ = c.X i * _
    rw [id,← label_eval,hu,zero_mul,mul_zero]
  let u : Three K := Pi.single 0 1
  let v : Three K := Pi.single 1 1
  have vn : v ≠ 0 := by simp [v]
  have nD : T v ≠ 0 := fun e => vn (inj (e.trans (map_zero _).symm))
  obtain ⟨w,hw⟩ := exists_dotProduct_eq_one _ nD
  have h := all_tests c.h.n T (fun i => pure_kill c.h.n i _ inj (sub i))
    (vecMulVec u w) u v
  simp [u,v,vecMul_vecMulVec] at h
  exact zero_ne_one (h.symm.trans hw)

theorem recover_off [IsAlgClosed K] {i : I} (hi : c.quad i ≠ 0) (safe : initialSafe a η)
    (non : a.V i ≠ 0) :
    ∃ g : coordinateHyperplane η, ∃ u, ¬ (c.d g.val u i = 0 ∧ c.e g.val u i = 0) := by
  by_contra! zero
  have both (g : coordinateHyperplane η) (u) :
      g.val ⬝ᵥ (a.V i *ᵥ c.A u) = 0 ∧ g.val ⬝ᵥ (a.V i *ᵥ c.B' u) = 0 := by
    obtain ⟨d,e⟩ := c.dot g.val u i
    rw [(zero g u).1] at d
    rw [(zero g u).2] at e
    constructor
    · apply mul_left_cancel₀ hi
      rw [mul_zero]
      simp only [quad,Pi.sub_apply,Pi.mul_apply]
      linear_combination c.X i * e - c.Y i * d
    apply mul_left_cancel₀ hi
    rw [mul_zero]
    simp only [quad,Pi.sub_apply,Pi.mul_apply]
    linear_combination c.Y i * e - c.Z' i * d
  have zero' (g : coordinateHyperplane η) (v : V K) : g.val ⬝ᵥ (a.V i *ᵥ v) = 0 := by
    obtain ⟨b,d,e,k,rfl⟩ := c.columns v
    simp only [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,(both g _).1,
      (both g _).2,smul_zero,add_zero]
  apply non
  have eq := middle_from_word a η safe i i 0 (by
    rintro _ ⟨B,hB,rfl⟩
    rw [zero_mul]
    change trace (a.V i * B) = 0
    rw [Matrix.trace_mul_comm,Matrix.trace]
    apply Finset.sum_eq_zero
    intro j _
    have h : B j ∈ coordinateHyperplane η :=
      (mem_matricesInto _ _).mp hB ⟨Pi.single j 1,by simp; rfl⟩
    have z := zero' ⟨B j,h⟩ (Pi.single j 1)
    simpa [Matrix.diag_apply,Matrix.mul_apply,dotProduct] using z)
  rwa [zero_smul] at eq

theorem no_three [IsAlgClosed K] (safe : initialSafe a η) (nz : ∀ i, a.V i ≠ 0)
    {i j k : I} (hi : c.Live i) (hj : c.Live j) (hk : c.Live k)
    (ij : c.param i ≠ c.param j) (ik : c.param i ≠ c.param k) (jk : c.param j ≠ c.param k) :
    False := by
  obtain ⟨s,hs⟩ := c.off
  obtain ⟨g,u,hit⟩ := c.recover_off hs safe (nz s)
  have all (h : coordinateHyperplane η) (v) :
      ∃ b : K, c.d h.val v = b • c.d g.val u ∧ c.e h.val v = b • c.e g.val u := by
    have dn : c.d g.val u i ≠ 0 := by
      intro eq
      obtain ⟨d,e⟩ := c.rigid hi hj hk ij ik jk (c.matching g u) eq
      exact hit (by rw [d,e];exact ⟨rfl,rfl⟩)
    let b := c.d h.val v i / c.d g.val u i
    obtain ⟨dh,eh,mh⟩ := c.matching h v
    obtain ⟨dg,eg,mg⟩ := c.matching g u
    let D := delta a η
    have mat : c.Matching (c.d h.val v - b • c.d g.val u) (c.e h.val v - b • c.e g.val u) := by
      refine ⟨D.sub_mem dh (D.smul_mem b dg),D.sub_mem eh (D.smul_mem b eg),?_⟩
      intro l hl
      rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
        mh l hl,mg l hl]
      ring
    obtain ⟨d,e⟩ := c.rigid hi hj hk ij ik jk mat (by
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,show b * _ = _ from div_mul_cancel₀ _ dn,sub_self])
    exact ⟨b,sub_eq_zero.mp d,sub_eq_zero.mp e⟩
  let x := c.X s * c.e g.val u s - c.Y s * c.d g.val u s
  let y := c.Y s * c.e g.val u s - c.Z' s * c.d g.val u s
  have nn : ¬(x = 0 ∧ y = 0) := by
    rintro ⟨x0,y0⟩
    apply hit
    unfold x at x0
    unfold y at y0
    constructor
    · apply mul_left_cancel₀ hs
      rw [mul_zero]
      simp only [quad,Pi.sub_apply,Pi.mul_apply]
      linear_combination c.Y s * x0 - c.X s * y0
    apply mul_left_cancel₀ hs
    rw [mul_zero]
    simp only [quad,Pi.sub_apply,Pi.mul_apply]
    linear_combination c.Z' s * x0 - c.Y s * y0
  apply c.no_sides x y nn
  intro h
  have eval (v) : h.val ⬝ᵥ (a.V s *ᵥ c.combo x y v) = 0 := by
    obtain ⟨b,d,e⟩ := all h v
    obtain ⟨r,t⟩ := c.dot h.val v s
    rw [d,Pi.smul_apply,smul_eq_mul] at r
    rw [e,Pi.smul_apply,smul_eq_mul] at t
    unfold combo
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      mulVec_sub,mulVec_smul,mulVec_smul,dotProduct_sub,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul]
    unfold x y
    linear_combination c.d g.val u s * t - c.e g.val u s * r
  have test (v p q) (l : c.A v = c.combo x y p) (r : c.B' v = c.combo x y q) :
      c.d h.val v = 0 ∧ c.e h.val v = 0 := by
    obtain ⟨b,d,e⟩ := all h v
    have z : b = 0 := by
      by_contra bn
      obtain ⟨m,n⟩ := c.dot h.val v s
      rw [d,Pi.smul_apply,smul_eq_mul,l,r,eval,eval,mul_zero,mul_zero,sub_zero] at m
      rw [e,Pi.smul_apply,smul_eq_mul,l,r,eval,eval,mul_zero,mul_zero,sub_zero] at n
      exact hit ⟨(mul_eq_zero.mp m).resolve_left bn,(mul_eq_zero.mp n).resolve_left bn⟩
    rw [d,e,z,zero_smul,zero_smul]
    trivial
  obtain ⟨a1,a2,a3,a4⟩ := c.sides x y
  exact ⟨(test _ _ _ a1 a2).1,(test _ _ _ a1 a2).2,(test _ _ _ a3 a4).1⟩

end Chart

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Chart.no_three

