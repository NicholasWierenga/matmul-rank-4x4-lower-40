module

public import DropTwo39

@[expose] public section

/-! On a projective line of 3-by-4 systems, some kernel contains a
singular physical map. The cofactor column is a polynomial generator
when the system has full row rank everywhere. -/
namespace Length39.Section.Cofactor
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open Polynomial
noncomputable section
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- The line argument of High39.Pencil.mark_root for an arbitrary
function that is polynomial on each affine line. -/
theorem root [FiniteDimensional K A] [IsAlgClosed K] (P : Submodule K A)
    (dp : 2 ≤ finrank K P) (mark : A → K) (mark_zero : mark 0 = 0)
    (mark_poly : ∀ x y : A, ∃ p : K[X], ∀ t, p.eval t = mark (x+t • y)) :
    ∃ f ∈ P, f ≠ 0 ∧ mark f = 0 := by
  by_contra! bad
  have pn : P ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨g,hg,gn⟩ := P.ne_bot_iff.mp pn
  have ex : ¬ P ≤ Submodule.span K {g} := by
    intro le
    have d := Submodule.finrank_mono le
    rw [finrank_span_singleton gn] at d
    omega
  obtain ⟨f,hf,fn⟩ := Set.not_subset.mp ex
  have along (x y : A) (hx : x ∈ P) (hy : y ∈ P) (ind : ∀ t : K, x+t • y ≠ 0)
      (t : K) : mark (x+t • y) = mark x := by
    obtain ⟨p,hp⟩ := mark_poly x y
    have all (s : K) : p.eval s ≠ 0 := by
      rw [hp]
      exact bad _ (P.add_mem hx (P.smul_mem _ hy)) (ind s)
    simpa only [hp,zero_smul,add_zero] using High39.Pencil.constant_poly p all t
  have many (c : K) (cn : c ≠ 0) : mark (c • f) = mark g := by
    have act : c • f ∉ Submodule.span K {g} := fun h =>
      fn ((Submodule.smul_mem_iff _ cn).mp h)
    have a : ∀ t : K, c • f + t • g ≠ 0 := fun t e => act
      (Submodule.mem_span_singleton.mpr ⟨-t,by rw [neg_smul];exact (eq_neg_of_add_eq_zero_left e).symm⟩)
    have b : ∀ t : K, g+t • f ≠ 0 := by
      intro t e
      have tn : t ≠ 0 := fun h => gn (by rwa [h,zero_smul,add_zero] at e)
      exact fn ((Submodule.smul_mem_iff _ tn).mp
        (by rw [eq_neg_of_add_eq_zero_right e];exact Submodule.neg_mem _ (Submodule.subset_span (by simp))))
    have z := along _ _ (P.smul_mem c hf) hg a 1
    rw [one_smul,add_comm] at z
    exact z.symm.trans (along _ _ hg hf b c)
  obtain ⟨p,hp⟩ := mark_poly 0 f
  have eq : p = C (mark g) := by
    apply eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0 : K)).infinite_compl.mono ?_
    intro t ht
    change eval t p = eval t (C (mark g))
    rw [hp,zero_add,eval_C,many t ht]
  have zero := hp 0
  rw [eq,eval_C,zero_smul,add_zero,mark_zero] at zero
  exact bad g hg gn zero

def minorColumn (M : M4 K) : V K := fun i => M.adjugate i 0

theorem column_zero : minorColumn (0 : M4 K) = 0 := by
  funext i
  simp [minorColumn]

theorem column_ker (M : M4 K) (h : ∀ i, M 0 i = 0) :
    M *ᵥ minorColumn M = 0 := by
  funext i
  change (M * M.adjugate) i 0 = 0
  rw [mul_adjugate,det_eq_zero_of_row_eq_zero 0 h,zero_smul]
  rfl

theorem column_ne (M : M4 K) (h : ∀ i, M 0 i = 0) (x : V K) (xn : x ≠ 0)
    (line : ∀ y : V K, M *ᵥ y = 0 → ∃ c : K, c • x = y) :
    minorColumn M ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp xn
  let N := M.updateRow 0 (Pi.single i 1)
  have inj : Function.Injective N.mulVec := by
    intro y z e
    have v : N *ᵥ (y-z) = 0 := by rw [mulVec_sub,e,sub_self]
    have vi : (y-z) i = 0 := by
      have t : N 0 ⬝ᵥ (y-z) = 0 := congrFun v 0
      simpa only [N,updateRow_self,single_dotProduct,one_mul] using t
    have my : M *ᵥ (y-z) = 0 := by
      funext j
      change M j ⬝ᵥ (y-z) = 0
      by_cases hj : j = 0
      · rw [hj,show M 0 = 0 from funext h,zero_dotProduct]
      have t : N j ⬝ᵥ (y-z) = 0 := congrFun v j
      rwa [show N j = M j from updateRow_ne hj] at t
    obtain ⟨c,hc⟩ := line _ my
    have hh : c * x i = 0 := (congrFun hc i).trans vi
    rw [(mul_eq_zero.mp hh).resolve_right hi,zero_smul] at hc
    exact sub_eq_zero.mp hc.symm
  have ne := ((Matrix.isUnit_iff_isUnit_det N).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero
  intro z
  exact ne ((adjugate_apply M i 0).symm.trans (congrFun z i))

def test (M : A →ₗ[K] M4 K) (L : V K →ₗ[K] M4 K) (h : A) :=
  (L (minorColumn (M h))).det

theorem test_poly (M : A →ₗ[K] M4 K) (L : V K →ₗ[K] M4 K) (x y : A) :
    ∃ p : K[X], ∀ t, p.eval t = test M L (x+t • y) := by
  let R : Matrix (Fin 4) (Fin 4) (K[X]) :=
    Matrix.of fun i j => C (M x i j) + X * C (M y i j)
  let F (i j : Fin 4) : V K →ₗ[K] K :=
    { toFun := fun v => L v i j
      map_add' := by intro u v; rw [map_add];rfl
      map_smul' := by intro c v;rw [map_smul];rfl }
  let B : Matrix (Fin 4) (Fin 4) (K[X]) := Matrix.of fun i j =>
    ∑ k, C (F i j (Pi.single k 1)) * R.adjugate k 0
  refine ⟨B.det,?_⟩
  intro t
  let φ := evalRingHom t
  have eq : φ.mapMatrix R = M (x+t • y) := by
    ext i j
    change eval t (C (M x i j) + X * C (M y i j)) = _
    rw [eval_add,eval_mul,eval_C,eval_C,eval_X,map_add,map_smul]
    rfl
  change φ B.det = _
  rw [RingHom.map_det,test]
  apply congrArg Matrix.det
  ext i j
  change φ (∑ k, C (F i j (Pi.single k 1)) * R.adjugate k 0) =
    F i j (minorColumn (M (x+t • y)))
  rw [map_sum]
  let U := (LinearMap.pi fun _ : Fin 4 => F i j)
  have val : (U.toMatrix' *ᵥ minorColumn (M (x+t • y))) 0 =
      F i j (minorColumn (M (x+t • y))) :=
    congrFun (LinearMap.toMatrix'_mulVec U _) 0
  rw [← val,mulVec,dotProduct]
  refine Finset.sum_congr rfl ?_
  intro k _
  have adj : φ (R.adjugate k 0) = (M (x+t • y)).adjugate k 0 := by
    change (φ.mapMatrix R.adjugate) k 0 = _
    rw [RingHom.map_adjugate,eq]
  rw [map_mul,adj]
  change eval t (C _) * _ = _
  rw [eval_C]
  rfl

end
end Length39.Section.Cofactor
