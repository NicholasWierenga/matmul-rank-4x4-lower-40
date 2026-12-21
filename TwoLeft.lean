module

public import AllBlocked
public import NoPencil

@[expose] public section

/-! The full response at dimension seven cannot kill a fixed
nonzero row on a three-space. Transport the conclusion back to
the original coefficients. -/
namespace High39.Planes
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

variable (Q : V K →ₗ[K] V K →ₗ[K] Y)

theorem small_if_four [IsAlgClosed K] (dim : finrank K Y ≤ 4)
    (cap : ∀ v, v ≠ 0 → finrank K (Q v).ker ≤ 1) : Small Q := by
  intro b bn
  by_contra! large
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ bn
  have gn : g ≠ 0 := by intro h;rw [h,zero_dotProduct] at hg;exact zero_ne_one hg
  let X := coordinateHyperplane g
  have dx : finrank K X = 3 := Nat.add_right_cancel (hyper_dim _ gn)
  have ex : ∃ H ≤ lineOf Q b, finrank K H = 3 := by
    by_cases d : finrank K (lineOf Q b) = 3
    · exact ⟨_,le_rfl,d⟩
    have all : lineOf Q b = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      apply le_antisymm (Submodule.finrank_le _)
      rw [show finrank K (V K) = 4 by simp [V]]
      omega
    exact ⟨X,by rw [all];exact le_top,dx⟩
  obtain ⟨H,le,dh⟩ := ex
  let T : H →ₗ[K] X →ₗ[K] Y :=
    { toFun := fun v => (Q v.val).domRestrict X
      map_add' := by intro u v;rw [Submodule.coe_add,map_add];rfl
      map_smul' := by intro c v;rw [Submodule.coe_smul,map_smul];rfl }
  obtain ⟨v,vn,x,xn,h⟩ := rank_drop (K:=K) (A:=H) (X:=X) (Y:=Y) dh dx dim T
  have low := cap v.val (fun e => vn (Subtype.ext e))
  have line := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show b ∈ (Q v.val).ker from le v.property))
    (by rw [finrank_span_singleton bn];exact low)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line.ge (show x.val ∈ (Q v.val).ker from h))
  have e : g ⬝ᵥ x.val = 0 := x.property
  rw [← hc,dotProduct_smul,hg,smul_eq_mul,mul_one] at e
  exact xn (Subtype.ext (hc.symm.trans (by rw [e,zero_smul];rfl)))

variable {I : Type*} [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}
variable {S : Set (V K)} {n : ℕ}

theorem rescale_kernel (hn : η ≠ 0) (c : I → Kˣ) (v : V K) :
    (response a η v).ker ≤ (response (a.rescale c) η v).ker := by
  intro b hb
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  obtain ⟨x,hx⟩ := (coordinateScale c).surjective z.val
  have mem : x ∈ fullZ a η := by
    rw [fullZ_iff _ _ hn]
    intro u
    rw [← rescale_product a η c u x,hx]
    exact (fullZ_iff _ _ hn _).mp z.property u
  let w : fullZ a η := ⟨x,mem⟩
  have eq : realize (a.rescale c) η z v = realize a η w v := by
    apply a.beta_injective
    refine (beta_realize _ _ z v).trans ?_
    rw [← hx,rescale_product,beta_realize]
  change b ᵥ* realize (a.rescale c) η z v = 0
  rw [eq]
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp hb) w

theorem small_full [IsAlgClosed K] (G : Window a η S n) (hr : Fintype.card I = 38)
    (many : 7 ≤ finrank K (fullZ a η)) : Small (response a η) := by
  obtain ⟨f,hf⟩ := G.live
  obtain ⟨_,c,J,R,_,rd,_⟩ := G.center _ hf
  let B := a.rescale c
  have big : 7 ≤ finrank K (fullZ B η) := by
    unfold B
    rw [full_dim_rescale a η G.prep.hη c];exact many
  let _ : AddCommGroup (planeValues B η) := Submodule.addCommGroup (R:=K) (M:=FullOutput B η) _
  have good := small_if_four (K:=K) (Y:=planeValues B η) (normalizedRead B η)
    (span_four rd hr big).le (fun v vn => by rw [normal_kernel];exact cap_ker (as_prepared rd) big v vn)
  intro b bn
  have sub : lineOf (response a η) b ≤ lineOf (normalizedRead B η) b := by
    intro v hv
    change b ∈ (normalizedRead B η v).ker
    rw [normal_kernel]
    exact rescale_kernel G.prep.hη c v hv
  exact (Submodule.finrank_mono sub).trans (good b bn)

theorem not_seven [IsAlgClosed K] (G : Window a η S 7) (hr : Fintype.card I = 38) :
    finrank K (fullZ a η) ≤ 6 := by
  by_contra! many
  obtain ⟨f,hf⟩ := G.live
  exact no_pencil (K:=K) (Y:=FullOutput a η) (response a η) G.line hf
    (fun x hx => (G.center _ hx).1) (fun v vn _ => cap_ker G.prep many v vn)
    (fun _ hg => all_charts G hr hg) (small_full G hr many)

theorem two_left [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ T m, Maximal b θ ∧ Thin b θ ∧ Window b θ T m ∧
      (m = 6 ∨ m = 7) ∧ finrank K (fullZ b θ) + 1 = m := by
  obtain ⟨b,θ,T,m,mx,thin,G,cases⟩ := three_left a hn hr
  refine ⟨b,θ,T,m,mx,thin,G,?_⟩
  have hi (e : m = 7) := not_seven (e ▸ G) hr
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at cases
  omega

end
end High39.Planes
#print axioms High39.Planes.no_pencil
#print axioms High39.Planes.not_seven
#print axioms High39.Planes.two_left
