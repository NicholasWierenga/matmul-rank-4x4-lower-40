module

public import RegularAlgebra40

@[expose] public section

/-! A fixed two-dimensional quotient of first defects lifts over every direction. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


abbrev firstRoom (a : Square K I) (η : V K) :=
  (orthSpace a η).map a.toCoefficients.gamma.range.mkQ

theorem tests_in_orth : a.toCoefficients.gamma.range ≤ orthSpace a η :=
  (le_coordinateOrthogonal_mul_iff _ _ _).mpr (Small.full_orth a η)

theorem kernel_firstOb (hn : η ≠ 0) : (firstOb a η).ker = Rank344.D a η := by
  ext d
  rw [LinearMap.mem_ker,Rank344.D,mem_conductor]
  constructor
  · rintro e _ ⟨A,hA,rfl⟩
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hn ⟨A,hA⟩
    have eq : vecMulVec η u = A := congrArg Subtype.val hu
    rw [← eq]
    exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun e u)
  intro h
  apply LinearMap.ext
  intro u
  exact (Submodule.Quotient.mk_eq_zero _).mpr (h _ (words_mem a η u))

theorem RegularCase.room [IsAlgClosed K] (A : RegularCase a η S) :
    finrank K (firstRoom a η) = 2 := by
  have d := count_kernel a.toCoefficients.gamma.range.mkQ (orthSpace a η)
  rw [Submodule.ker_mkQ,inf_eq_right.mpr tests_in_orth,
    a.finrank_range_gamma,Fintype.card_fin,A.saturated.2] at d
  exact Nat.add_right_cancel d

theorem RegularCase.orth_fibre [IsAlgClosed K] (A : RegularCase a η S)
    (hr : Live a η r) (small : finrank K (pairZ a η r s) ≤ 3)
    (fr : f ⬝ᵥ r = 0) (fs : f ⬝ᵥ s = 0) :
    fibre (secondOb a η) f = orthSpace a η := by
  have sub : fibre (secondOb a η) f ≤
      coordinateOrthogonal (plane (words a η r) (words a η s) * B0 a η) := by
    intro z hz
    rw [coordinateOrthogonal_mul,plane_mem]
    exact ⟨mem_second.mp hz _ fr,mem_second.mp hz _ fs⟩
  have cap := Submodule.finrank_mono sub
  rw [finrank_coordinateOrthogonal,A.data.size] at cap
  exact (Submodule.eq_of_le_of_finrank_le
    (show orthSpace a η ≤ fibre (secondOb a η) f from fun _ h =>
      mem_second.mpr fun x _ => (mem_orthSpace A.data.win.prep.hη).mp h x)
    (cap.trans ((Nat.sub_le_sub_left (pair_bound A.data.win.prep.hη hr small) 39).trans_eq
      A.saturated.2.symm))).symm

theorem RegularCase.first_fibre [IsAlgClosed K] (A : RegularCase a η S)
    (fn : f ≠ 0) (eq : fibre (secondOb a η) f = orthSpace a η)
    (fx : f ⬝ᵥ x ≠ 0) :
    (atD a η f).map ((firstOb a η).flip x) = firstRoom a η := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨d,hd,rfl⟩
    refine ⟨words a η x * d,eq.le ?_,rfl⟩
    apply mem_second.mpr
    intro y hy
    rw [mul_left_comm]
    exact Small.full_orth _ _
      (Submodule.mul_mem_mul (words_mem _ _ _) (mem_atD.mp hd _ hy))
  have d := fibre_size (firstOb a η) f x fx
  rw [kernel_firstOb A.data.win.prep.hη,A.saturated.1] at d
  rw [A.room]
  exact (show ∀ n : ℕ, 3 ≤ n+1 → 2 ≤ n by omega) _ ((A.lower fn).trans_eq d.symm)

theorem RegularCase.all_defects [IsAlgClosed K] (A : RegularCase a η S)
    (q : firstRoom a η) (g : V K) : tensor g q.val ∈ (firstOb a η).range := by
  obtain ⟨U,op,ne,ok⟩ := sparse_open A.no_rich
  have exists_at (f) (hf : f ∈ U ∩ S) : tensor f q.val ∈ (firstOb a η).range := by
    have fn := (A.data.win.center f hf.2).1
    obtain ⟨r,s,live,_,fr,fs,cap⟩ := ok f hf.1
    obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ fn
    have fv := (dotProduct_comm _ _).trans hv
    have nz : f ⬝ᵥ v ≠ 0 := fv.trans_ne one_ne_zero
    obtain ⟨y,hy,hit⟩ := (A.first_fibre fn (A.orth_fibre live cap fr fs) nz).ge q.property
    refine ⟨y,LinearMap.ext fun x => ?_⟩
    change firstOb a η y v = q.val at hit
    change firstOb a η y x = (f ⬝ᵥ x) • q.val
    rw [fibre_value _ _ _ hy _ nz,hit,fv,div_one]
  obtain ⟨f,hf⟩ := meet_open _ _ op A.data.win.line ne A.data.win.live
  obtain ⟨t,tn,ht⟩ := (op.inter A.data.win.line).line _ hf g
  have h := exists_at _ ht
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at h
  exact (Submodule.smul_mem_iff _ tn).mp
    (((firstOb a η).range.add_mem_iff_right (exists_at _ hf)).mp h)

structure FirstLift (a : Square K I) (η : V K) (δ : firstRoom a η) where
  q : I → K
  mem : q ∈ orthSpace a η
  repr : a.toCoefficients.gamma.range.mkQ q = δ.val
  y : V K →ₗ[K] I → K
  C : V K → V K → M4 K
  eq : ∀ f x : V K, words a η x * y f = a.toCoefficients.gamma (C f x) + (f ⬝ᵥ x) • q

theorem RegularCase.lift [IsAlgClosed K] (A : RegularCase a η S)
    (δ : firstRoom a η) : Nonempty (FirstLift a η δ) := by
  obtain ⟨q,hq,repr⟩ := δ.property
  obtain ⟨L,hL⟩ := partial_inverse (firstOb a η)
  let Y := L.comp (tensor.flip δ.val)
  have all (f x : V K) : ∃ C, words a η x * Y f =
      a.toCoefficients.gamma C + (f ⬝ᵥ x) • q := by
    have e : firstOb a η (Y f) = tensor f δ.val := hL _ (A.all_defects δ f)
    have m : words a η x * Y f - (f ⬝ᵥ x) • q ∈ a.toCoefficients.gamma.range := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      rw [← Submodule.mkQ_apply,map_sub,map_smul,repr]
      exact sub_eq_zero.mpr (DFunLike.congr_fun e x)
    obtain ⟨C,hC⟩ := m
    exact ⟨C,(eq_sub_iff_add_eq.mp hC).symm⟩
  choose C hC using all
  exact ⟨⟨q,hq,repr,Y,C,hC⟩⟩

def firstOut (a : Square K I) := Fintype.linearCombination K a.U

theorem first_beta (B C : M4 K) :
    firstOut a (a.toCoefficients.gamma C * a.toCoefficients.beta B) = C * B := by
  rw [a.rotate.exact_formula,firstOut,Fintype.linearCombination_apply,mul_comm]
  rfl

variable {δ : firstRoom a η}
namespace FirstLift
variable (D : FirstLift a η δ)

def shift (M : M4 K) : FirstLift a η δ where
  q := D.q - a.toCoefficients.gamma M
  mem := Submodule.sub_mem _ D.mem (tests_in_orth (show a.toCoefficients.gamma M ∈
    a.toCoefficients.gamma.range from ⟨M,rfl⟩))
  repr := by
    rw [map_sub,D.repr,show a.toCoefficients.gamma.range.mkQ _ = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨M,rfl⟩,sub_zero]
  y := D.y
  C f x := D.C f x + (f ⬝ᵥ x) • M
  eq f x := by
    rw [D.eq,map_add,map_smul,smul_sub];abel

def prod (z : fullZ a η) (x : V K) := firstOut a (D.q * a.toCoefficients.beta (realize a η z x))

theorem cross (z : fullZ a η) (f x y : V K) :
    D.C f x * realize a η z y + (f ⬝ᵥ x) • D.prod z y =
    D.C f y * realize a η z x + (f ⬝ᵥ y) • D.prod z x := by
  have calc' (u v : V K) :
      firstOut a (words a η u * D.y f * (words a η v * z.val)) =
        D.C f u * realize a η z v + (f ⬝ᵥ u) • D.prod z v := by
    rw [D.eq,← beta_realize a η z,add_mul,smul_mul_assoc,map_add,map_smul,first_beta]
    rfl
  rw [← calc',← calc',mul_mul_mul_comm,mul_mul_mul_comm (words a η y),mul_comm (words a η x)]

end FirstLift

variable {δ : firstRoom a η}

namespace FullAction
variable (T : FullAction a η r)

theorem table (x t : V K) (z : fullZ a η) :
    T.P x t ᵥ* realize a η z r = t ᵥ* realize a η z x := DFunLike.congr_fun (T.act x t) z

include T in
theorem move (x : V K) (M : M4 K) :
    ∃ N : M4 K, ∀ z : fullZ a η, M * realize a η z x = N * realize a η z r := by
  let N := rowLinearEquiv.symm ((T.P x).comp M.vecMulLinear)
  refine ⟨N,fun z => ?_⟩
  apply rowLinearEquiv.injective
  apply LinearMap.ext
  intro t
  have e : t ᵥ* N = T.P x (t ᵥ* M) := by
    have h : rowLinearEquiv N = (T.P x).comp M.vecMulLinear := rowLinearEquiv.apply_symm_apply _
    rw [rowLinearEquiv_apply] at h
    exact DFunLike.congr_fun h t
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply,
    ← vecMul_vecMul,← vecMul_vecMul,e,T.table]

end FullAction

namespace FirstLift
variable (D : FirstLift a η δ)

include D in
theorem adjust (T : FullAction a η r) :
    ∃ E : FirstLift a η δ, ∀ z, E.prod z r = 0 := by
  have dim := hyper_dim r T.rn
  obtain ⟨f,hf,fn⟩ := (coordinateHyperplane r).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp
    (show 1 ≤ finrank K (coordinateHyperplane r) by omega))
  have fr := (dotProduct_comm f r).trans hf
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ fn
  have fx := (dotProduct_comm f x).trans hx
  obtain ⟨N,m⟩ := T.move x (D.C f r)
  refine ⟨D.shift (N - D.C f x),fun z => ?_⟩
  have eq := D.cross z f r x
  rw [fr,zero_smul,add_zero,fx,one_smul,m] at eq
  change firstOut a ((D.q - a.toCoefficients.gamma (N - D.C f x)) *
    a.toCoefficients.beta (realize a η z r)) = 0
  rw [sub_mul,map_sub,first_beta,Matrix.sub_mul]
  exact sub_eq_zero.mpr (eq_sub_iff_add_eq'.mpr eq.symm)

omit [Fintype I] in
theorem paired_column {K : Type*} [Field K] (p q : V K) :
    ∃ f : V K, f ≠ 0 ∧ f ⬝ᵥ p = 0 ∧ f ⬝ᵥ q = 0 := by
  obtain ⟨f,fn,a,b,_⟩ := triple_perp p q 0
  exact ⟨f,fn,a,b⟩

theorem transport (T : FullAction a η r) (zero : ∀ z, D.prod z r = 0)
    (f : V K) (ok : f ⬝ᵥ r = 0 ∨ ∀ z v, D.prod z v = 0) (x t : V K) :
    t ᵥ* D.C f x = T.P x (t ᵥ* D.C f r) := by
  apply T.inj
  rw [T.act]
  apply LinearMap.ext
  intro z
  have eq := D.cross z f x r
  have val : (f ⬝ᵥ r) • D.prod z x = 0 := by
    rcases ok with h|h
    · rw [h,zero_smul]
    rw [h,smul_zero]
  rw [val,zero,smul_zero,add_zero,add_zero] at eq
  change (t ᵥ* D.C f x) ᵥ* realize a η z r = (t ᵥ* D.C f r) ᵥ* realize a η z x
  rw [vecMul_vecMul,vecMul_vecMul,eq]

theorem all_zero (T : FullAction a η r) (zero : ∀ z, D.prod z r = 0) :
    ∀ z x, D.prod z x = 0 := by
  intro z x
  obtain ⟨f,fn,fr,fx⟩ := paired_column r x
  obtain ⟨y,hy⟩ := exists_dotProduct_eq_one _ fn
  have fy := (dotProduct_comm f y).trans hy
  have eq := D.cross z f x y
  have swap : D.C f x * realize a η z y = D.C f y * realize a η z x := by
    apply rowLinearEquiv.injective
    apply LinearMap.ext
    intro t
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply,
      ← vecMul_vecMul,← vecMul_vecMul,D.transport T zero _ (Or.inl fr) x,D.transport T zero _ (Or.inl fr) y,
      ← T.table y,← T.table x,T.commute]
  rw [fx,zero_smul,add_zero,fy,one_smul,swap] at eq
  exact (add_left_cancel (eq.symm.trans (add_zero _).symm))

end FirstLift

end
end Length39.Three

#print axioms Length39.Three.FirstLift.all_zero

