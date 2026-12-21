module

public import FourSecond344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


namespace Chart
variable (c : Chart a η)

/-! Overlapping shifts of the four columns give three pairs of
residuals. On the conic the second residual is the parameter times
the first one. -/

def readL (g : V K) := a.toCoefficients.beta.comp ((vecMulVecBilin K K).flip g)

def d (g : V K) : Three K →ₗ[K] (I → K) :=
  (LinearMap.mulLeft K c.X).comp ((readL (a:=a) g).comp c.B') -
    (LinearMap.mulLeft K c.Y).comp ((readL (a:=a) g).comp c.A)
def e (g : V K) : Three K →ₗ[K] (I → K) :=
  (LinearMap.mulLeft K c.Y).comp ((readL (a:=a) g).comp c.B') -
    (LinearMap.mulLeft K c.Z').comp ((readL (a:=a) g).comp c.A)

theorem d_eq (g u) : c.d g u = c.X * read a (c.B' u) g - c.Y * read a (c.A u) g := rfl
theorem e_eq (g u) : c.e g u = c.Y * read a (c.B' u) g - c.Z' * read a (c.A u) g := rfl

theorem residual (g : coordinateHyperplane η) (u : Three K) :
    c.d g.val u ∈ delta a η ∧ c.e g.val u ∈ delta a η := by
  let D := delta a η
  have r₀ : c.d g.val c.t.p ∈ D := by
    rw [d_eq,B',← c.fst]
    exact read_delta _ _ _ _ c.h
  have r₁ : c.d g.val c.t.q ∈ D := by
    rw [d_eq,A,c.fst]
    exact read_delta _ _ _ _ c.h
  have s₁ : c.e g.val c.t.q ∈ D := by
    rw [e_eq,B',← c.snd]
    exact read_delta _ _ _ _ c.h
  have s₂ : c.e g.val c.t.r ∈ D := by
    rw [e_eq,A,c.snd]
    exact read_delta _ _ _ _ c.h
  have s₀ : c.e g.val c.t.p ∈ D := by
    have eq : c.e g.val c.t.p =
        (c.X * read a (c.A c.t.r) g.val - c.Z' * read a (c.A c.t.p) g.val) - c.d g.val c.t.q := by
      rw [e_eq,d_eq,A,B',← c.fst,← c.snd]
      abel
    rw [eq]
    exact D.sub_mem (read_delta _ _ _ _ c.h) r₁
  have r₂ : c.d g.val c.t.r ∈ D := by
    have eq : c.d g.val c.t.r =
        (c.X * read a (c.B' c.t.r) g.val - c.Z' * read a (c.B' c.t.p) g.val) - c.e g.val c.t.q := by
      rw [e_eq,d_eq,A,B',← c.fst,← c.snd]
      abel
    rw [eq]
    exact D.sub_mem (read_delta _ _ _ _ c.h) s₁
  obtain ⟨x,y,z,rfl⟩ := c.t.span u
  simp only [map_add,map_smul]
  exact ⟨D.add_mem (D.add_mem (D.smul_mem x r₀) (D.smul_mem y r₁)) (D.smul_mem z r₂),
    D.add_mem (D.add_mem (D.smul_mem x s₀) (D.smul_mem y s₁)) (D.smul_mem z s₂)⟩

theorem fullOut (g x : V K) (u : Three K) :
    gammaOut a (rectWord a η u * read a x g) = (g ⬝ᵥ η) • vecMulVec x u := by
  change gammaOut a (a.toCoefficients.alpha (vecMulVec η u) *
    a.toCoefficients.beta (vecMulVec x g)) = _
  rw [gammaOut_mul,mul_vecMulVec,vecMulVec_mulVec,op_smul_eq_smul,smul_vecMulVec]

theorem ab (u : Three K) (un : u ≠ 0) (x y : K)
    (eq : x • c.B' u - y • c.A u = 0) : x = 0 ∧ y = 0 := by
  have nz : c.A u ≠ 0 := fun h => un (arrow_inj c.p c.f c.fn (h.trans (map_zero _).symm))
  by_cases xn : x = 0
  · rw [xn,zero_smul,zero_sub,neg_eq_zero] at eq
    exact ⟨xn,(smul_eq_zero.mp eq).resolve_right nz⟩
  apply False.elim
  apply arrow_ind c.p c.f c.g c.independent u un (x⁻¹*y)
  rw [mul_smul,← sub_eq_zero.mp eq,inv_smul_smul₀ xn]

theorem lift_row (i : I) (x y : K)
    (eq : ∀ u, a.V i *ᵥ (x • c.B' u - y • c.A u) ∈ Submodule.span K {η})
    (u : Three K) : a.V i *ᵥ (x • c.B' u - y • c.A u) = 0 := by
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (eq u)
  by_cases kn : k = 0
  · rw [← hk,kn,zero_smul]
  have mem : η ∈ (a.V i).mulVecLin.range :=
    ((a.V i).mulVecLin.range.smul_mem_iff kn).mp ⟨_,hk.symm⟩
  let H := (a.V i).mulVecLin.comp (x • c.B' - y • c.A)
  have sub : H.range ≤ Submodule.span K {η} := by rintro _ ⟨v,rfl⟩;exact eq v
  have hi := Submodule.finrank_mono sub
  have d := H.finrank_range_add_finrank_ker
  rw [finrank_span_singleton c.h.n.nonzero] at hi
  rw [show finrank K (Three K) = 3 by simp [Three]] at d
  obtain ⟨v,hv,vn⟩ := H.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  obtain ⟨rfl,rfl⟩ := c.ab v vn x y (c.h.n.regular i mem
    ((LinearMap.mem_ker.mp hv).trans (map_zero _).symm))
  rw [zero_smul,zero_smul,sub_zero,mulVec_zero]

theorem distinct (t : K) : ∃ g : coordinateHyperplane η, ∃ u, c.e g.val u ≠ t • c.d g.val u := by
  by_contra! same
  have all (g : V K) (u : Three K) : c.e g u = t • c.d g u := by
    funext i
    let x := c.Y i - t*c.X i
    let y := c.Z' i - t*c.Y i
    have reading (h : V K) (v : Three K) :
        h ⬝ᵥ (a.V i *ᵥ (x • c.B' v - y • c.A v)) =
          (c.e h v - t • c.d h v) i := by
      rw [e_eq,d_eq,mulVec_sub,mulVec_smul,mulVec_smul,dotProduct_sub,dotProduct_smul,
        dotProduct_smul]
      simp only [Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,read_eq,x,y]
      ring
    have eq (v : Three K) : a.V i *ᵥ (x • c.B' v - y • c.A v) ∈ Submodule.span K {η} := by
      apply pair_span
      intro h
      rw [reading,same h,sub_self]
      rfl
    have z := reading g u
    rw [c.lift_row i x y eq,dotProduct_zero] at z
    exact sub_eq_zero.mp z.symm
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ c.h.n.nonzero
  obtain ⟨u,un⟩ := exists_ne (0 : Three K)
  have bad := congrArg (gammaOut a) (all g u)
  rw [e_eq,d_eq,map_sub,map_smul,map_sub,X,Y,Z',fullOut,fullOut,fullOut,fullOut,hg,
    one_smul,one_smul,one_smul,one_smul] at bad
  let v := c.t.q - t • c.t.p
  have vn : v ≠ 0 := by
    intro z
    apply arrow_ind c.p c.f c.g c.independent c.t.p (by
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by rw [c.h.hr];decide)
      exact fun h => c.live i (by rw [h,map_zero];rfl)) t
    rw [← c.fst,show c.t.q = _ from sub_eq_zero.mp z,map_smul]
  obtain ⟨w,hw⟩ := exists_dotProduct_eq_one v vn
  have eq := congrArg (fun M => M *ᵥ w) bad
  simp only [sub_mulVec,smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul] at eq
  have zero : (v ⬝ᵥ w) • c.B' u - ((c.t.r - t • c.t.q) ⬝ᵥ w) • c.A u = 0 := by
    unfold v
    rw [sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct]
    rw [← sub_eq_zero] at eq
    refine Eq.trans ?_ eq
    module
  have h := (c.ab _ un _ _ zero).1
  exact zero_ne_one (h.symm.trans ((dotProduct_comm _ _).trans hw))

end Chart

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Chart.distinct

