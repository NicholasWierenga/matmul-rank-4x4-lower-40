module

public import OneRefined40

@[expose] public section

namespace Length39.Four.Relations.Global
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p s : V K} {S : Set (V K)}

namespace Pencil
variable (P : Pencil a η S)

abbrev Labels := {i : I // i ∉ P.erase}
abbrev Cut := P.Labels → K
def cut : (I → K) →ₐ[K] P.Cut := AlgHom.pi fun i : P.Labels => Pi.evalAlgHom K _ i.val
abbrev mult := P.cut.toLinearMap.comp P.m
abbrev inputs := P.mult.range
abbrev base := (B0 a η).map P.cut.toLinearMap
abbrev tests := P.cut.toLinearMap.comp a.toCoefficients.gamma
abbrev outputs := P.tests.range
abbrev coeff := conductor P.outputs P.inputs
abbrev d := finrank K P.coeff
abbrev prod := P.M * B0 a η
abbrev price := finrank K P.prod

theorem puncture_eq (x : I → K) (off : ∀ i ∈ P.erase, x i = 0) :
    ∑ i : P.Labels, x i.val = ∑ i : I, x i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ P.erase)]
  rw [Finset.sum_eq_zero (f:=fun i : P.erase => x i.val) (fun i _ => off _ i.property),zero_add]

theorem cut_off (x : I → K) (off : ∀ i ∈ P.erase, x i = 0) (h : P.cut x = 0) :
    x = 0 := by
  funext i
  by_cases hi : i ∈ P.erase
  · exact off i hi
  exact congrFun h ⟨i,hi⟩

theorem product_dim (N : Submodule K (I → K)) :
    finrank K (P.inputs * N.map P.cut.toLinearMap) = finrank K (P.M * N) := by
  have off (z) (hz : z ∈ P.M * N) : ∀ i ∈ P.erase, z i = 0 := by
    refine Submodule.mul_induction_on (C:=fun z => ∀ i ∈ P.erase, z i = 0) hz ?_ ?_
    · rintro _ ⟨u,rfl⟩ y _ i hi
      rw [Pi.mul_apply,show P.m u i = 0 from hi u,zero_mul]
    intro x y hx hy i hi
    rw [Pi.add_apply,hx i hi,hy i hi,zero_add]
  have inj : Function.Injective (P.cut.toLinearMap.domRestrict (P.M * N)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    exact Subtype.ext (P.cut_off z.val (off _ z.property) hz)
  rw [inputs,mult,LinearMap.range_comp,← Submodule.map_mul,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj inj]

theorem tests_inj [Infinite K] : Function.Injective P.tests := by
  apply (injective_iff_map_eq_zero _).mpr
  intro C hc
  let G := a.toCoefficients.supportedTestImage P.erase
  have h := (a.supportedTestImage_mass P.erase).trans
    ((a.rotate.finrank_span_coefficients_le_ncard P.erase).trans P.few)
  rw [Fintype.card_fin] at h
  have eq : G = ⊥ := Submodule.finrank_eq_zero.mp (by unfold G;omega)
  have mem : C ∈ a.toCoefficients.supportedTests P.erase :=
    (Coefficients.mem_supportedTests _ _ _).mpr fun i hi => congrFun hc ⟨i,hi⟩
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,map_zero]
  apply LinearMap.ext
  intro u
  have hz : u ᵥ* C ∈ G := le_iSup
    (fun D : a.toCoefficients.supportedTests P.erase => D.val.vecMulLinear.range) ⟨C,mem⟩ ⟨u,rfl⟩
  exact eq.le hz

theorem mult_inj : Function.Injective P.mult := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have eq : P.m u = 0 := P.cut_off _ (fun i hi => hi u) hu
  exact word_injective a η P.J P.A.data.win.prep.hη (rows_inj P.J P.R P.right)
    (eq.trans (map_zero _).symm)

theorem live [Infinite K] : ∃ u, ∀ i, P.mult u i ≠ 0 := by
  let F (i : P.Labels) := (LinearMap.proj i).comp P.mult
  have op : OpenLine K (Set.univ : Set (P3 K)) := by
    intro x hx y
    simp
  obtain ⟨u,_,hu⟩ := op.avoid Set.univ_nonempty (fun i => (F i).ker) (by
    intro i h
    exact i.property (fun v => LinearMap.mem_ker.mp (show v ∈ (F i).ker from h.ge trivial)))
  exact ⟨u,hu⟩

theorem orth : P.base ≤ coordinateOrthogonal (P.inputs * P.outputs) := by
  let N := a.toCoefficients.gamma.range
  have eq : P.inputs * P.outputs = (P.M * N).map P.cut.toLinearMap := by
    rw [Submodule.map_mul,inputs,mult,outputs,tests,LinearMap.range_comp,LinearMap.range_comp]
  rw [eq]
  rintro _ ⟨b,hb,rfl⟩ _ ⟨x,hx,rfl⟩
  have off (i : I) (hi : i ∈ P.erase) : x i = 0 := by
    refine Submodule.mul_induction_on (C:=fun x => x i = 0) hx ?_ ?_
    · rintro _ ⟨u,rfl⟩ y _
      rw [Pi.mul_apply,show P.m u i = 0 from hi u,zero_mul]
    intro c d hc hd
    rw [Pi.add_apply,hc,hd,zero_add]
  have sub : P.M * N ≤ Rank344.M a η * N :=
    Submodule.mul_le.mpr (fun m hm n hn => Submodule.mul_mem_mul (M_sub _ _ _ hm) hn)
  change ∑ i : P.Labels, x i.val * b i.val = 0
  rw [P.puncture_eq (fun i => x i * b i) (fun i hi => by rw [off i hi,zero_mul])]
  exact (dotProduct_comm x b).trans (Small.full_orth _ _ (sub hx) b hb)

theorem bounds [Infinite K] :
    48 ≤ P.d + 2 * P.cost ∧ 57 + P.price + P.k ≤ 2 * P.d + 3 * P.cost := by
  obtain ⟨u,live⟩ := P.live
  let c : P.Labels → Kˣ := fun i => Units.mk0 _ (live i)
  have card : P.k + Fintype.card P.Labels = 39 := by
    change P.erase.ncard + Fintype.card ↑P.eraseᶜ = 39
    rw [Set.fintypeCard_eq_ncard,Set.ncard_add_ncard_compl,Nat.card_eq_fintype_card,P.A.data.size]
  have three : finrank K P.inputs = 3 :=
    (LinearMap.finrank_range_of_inj P.mult_inj).trans (by simp [P3])
  have size : finrank K P.outputs = 16 :=
    (LinearMap.finrank_range_of_inj P.tests_inj).trans (by simp [Module.finrank_matrix])
  have d := normalize P.inputs P.outputs P.base c ⟨u,rfl⟩ three size P.orth
  have e : finrank K (P.inputs * P.outputs) = P.cost := by
    rw [outputs,tests,LinearMap.range_comp]
    exact P.product_dim _
  have b : finrank K (P.inputs * P.base) = P.price := P.product_dim _
  rw [e,b] at d
  exact ⟨d.1,(show ∀ a k r e n : ℕ, k+n=39 → 96+a ≤ 2*r+3*e+n → 57+a+k ≤ 2*r+3*e by omega)
    _ _ _ _ _ card d.2⟩

end Pencil

end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.Pencil.bounds
