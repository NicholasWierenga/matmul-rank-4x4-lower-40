module

public import CenterChange40
public import StrandSize40

@[expose] public section

/-! One corrected word works for the entire inverse image of
each defect direction with a three-dimensional center space. -/
namespace Length39.FiveJump
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth DefectRatio Length39.Section Length39.Section.System
open FiveVar
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {v f r : V K}
variable {L E : Submodule K (I → K)}
variable {H : Submodule K (V K)} {D : Submodule K (Maps K)}

variable {q : QuotB a η}
namespace Restricted
variable [IsAlgClosed K] (A : FixedCharts a η S 5 D)
include A

omit [IsAlgClosed K] in
theorem simple_injective (hf : f ∈ S) :
    Function.Injective (simpleClass D f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  have mem : tensor f s ∈ D := (Submodule.Quotient.mk_eq_zero _).mp hs
  have z : tensor f s = 0 := congrArg Subtype.val (A.detect hf
    (show ((restrict f).domRestrict D) ⟨_,mem⟩ = ((restrict f).domRestrict D) 0 from
      (restrict_tensor f s).trans (map_zero _).symm))
  obtain ⟨u,h⟩ := exists_dotProduct_eq_one _ (A.base.data.win.center _ hf).1
  have e : (f ⬝ᵥ u) • s = 0 := DFunLike.congr_fun z u
  rwa [dotProduct_comm,h,one_smul] at e

theorem adjust (d : 3 ≤ finrank K (angles q)) (ne : (S ∩ (angles q : Set (V K))).Nonempty) :
    ∃ B : M4 K, ∀ (y : I → K) (g : V K), globalDefect a η y = tensor g q →
      ∀ b, High39.Last.columns a η y b - tensor g (B *ᵥ b) ∈ D := by
  let Q := globalDefect a η
  obtain ⟨L,hL⟩ := partial_inverse Q
  let σ := L.comp (tensor.flip q)
  have law (g) (hg : g ∈ angles q) : Q (σ g) = tensor g q := hL _ hg
  let F : V K →ₗ[K] V K →ₗ[K] Maps K := ((High39.Last.columns a η).comp σ).flip
  obtain ⟨f,hf,fh⟩ := ne
  let J := simpleClass D f
  let M := J.leftInverse.comp (D.mkQ.comp (F.flip f))
  let B := LinearMap.toMatrix' M
  refine ⟨B,?_⟩
  intro y g h b
  have good (u) (_ : u ∈ S) (hu : u ∈ angles q) :
      restrict u (F b u) ∈ projectedMaps a η u := by
    have inc : σ u ∈ atZ a η u := by
      rw [← global_fibre]
      intro v hv
      change Q (σ u) v = 0
      rw [law u hu]
      change (u ⬝ᵥ v) • q = 0
      rw [hv,zero_smul]
    exact projected_in inc b
  obtain ⟨s,hs⟩ := uniform A d ⟨f,hf,fh⟩ (F b) good
  have eq : J s = D.mkQ (F b f) := by
    have z := (Submodule.Quotient.mk_eq_zero D).mpr (hs f fh)
    change D.mkQ (F b f - tensor f s) = 0 at z
    rw [map_sub] at z
    exact (sub_eq_zero.mp z).symm
  have bs : B *ᵥ b = s := by
    change M.toMatrix' *ᵥ b = _
    rw [LinearMap.toMatrix'_mulVec]
    change J.leftInverse (D.mkQ (F b f)) = _
    rw [← eq,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (simple_injective A hf))]
  have live : g ∈ angles q := ⟨y,h⟩
  have core : y - σ g ∈ fullZ a η := by
    rw [← global_ker A.base.data.win.prep.hη,LinearMap.mem_ker,map_sub,h,law g live,sub_self]
  have col : High39.Last.columns a η (y - σ g) b ∈ D := A.sub (full_in core b)
  rw [map_sub,LinearMap.sub_apply] at col
  rw [bs,← sub_add_sub_cancel (High39.Last.columns a η y b) (F b g) (tensor g s)]
  exact D.add_mem col (hs _ live)

omit A [IsAlgClosed K] in
theorem precise {y z : I → K} {g : V K} (h : globalDefect a η y = tensor g q)
    (hz : (B0 a η).mkQ z = q) (B : M4 K) (u : V K) :
    words a η u * y = a.toCoefficients.beta (block a η y u - (g ⬝ᵥ u) • B) +
      (g ⬝ᵥ u) • (z - a.toCoefficients.beta (a.toCoefficients.beta.leftInverse z - B)) ∧
    (block a η y u - (g ⬝ᵥ u) • B) *ᵥ η =
      (g ⬝ᵥ u) • ((a.toCoefficients.beta.leftInverse z - B) *ᵥ η) := by
  let t := g ⬝ᵥ u
  let β := a.toCoefficients.beta
  let x := words a η u * y
  have e : (B0 a η).mkQ x = t • q := DFunLike.congr_fun h u
  have mem : x - t • z ∈ B0 a η := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (B0 a η).mkQ (x - t • z) = 0
    rw [map_sub,map_smul,hz,e,sub_self]
  obtain ⟨L,hL,eq⟩ := mem
  have lin : β.leftInverse x - t • β.leftInverse z = L := by
    rw [← map_smul,← map_sub,← eq]
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective) L
  have adj : block a η y u - t • B = L + t • (β.leftInverse z - B) := by
    change β.leftInverse x - t • B = _
    rw [← lin,smul_sub]
    abel
  change x = β (block a η y u - t • B) + t • (z - β (β.leftInverse z - B)) ∧
    (block a η y u - t • B) *ᵥ η = t • ((β.leftInverse z - B) *ᵥ η)
  rw [adj]
  constructor
  · change β L = x - t • z at eq
    rw [map_add,map_smul,eq,smul_sub]
    abel
  rw [add_mulVec,base_zero hL,zero_add,smul_mulVec]

omit A [IsAlgClosed K] in
theorem small {B : M4 K} {u : V K} (nil : B *ᵥ η = 0)
    (good : ∀ b, B *ᵥ b ∈ (evalAt D u).range) :
    a.toCoefficients.beta B ∈ smallCode a η (coordinateOrthogonal (evalAt D u).range) := by
  let R := B.vecMulLinear.codRestrict (coordinateHyperplane η)
    (fun x => (mem_matricesInto _ _).mp (Twins.into nil) ⟨x,rfl⟩)
  refine ⟨R,?_,?_⟩
  · change R ∈ smallRows η (coordinateOrthogonal (evalAt D u).range)
    rw [smallRows,Submodule.mem_iInf]
    intro v
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact blocked_matrix (fun y => v.property _ (good y))
  have e : (coordinateHyperplane η).subtype.comp R = rowLinearEquiv B := by
    rw [rowLinearEquiv_apply];rfl
  change a.toCoefficients.beta (rowLinearEquiv.symm ((coordinateHyperplane η).subtype.comp R)) = _
  rw [e,LinearEquiv.symm_apply_apply]

theorem correction (qn : q ≠ 0) (d : 3 ≤ finrank K (angles q))
    (ne : (S ∩ (angles q : Set (V K))).Nonempty) :
    ∃ w : I → K, w ≠ 0 ∧ ∀ u, (strands q).map (LinearMap.mulLeft K (words a η u)) ≤
      smallCode a η (coordinateOrthogonal (evalAt D u).range) ⊔ Submodule.span K {w} := by
  obtain ⟨B,hB⟩ := adjust A d ne
  obtain ⟨z,hz⟩ := (B0 a η).mkQ_surjective q
  let M := a.toCoefficients.beta.leftInverse z - B
  have nil : M *ᵥ η = 0 := by
    obtain ⟨f,hf,y,hy⟩ := ne
    have eq : High39.Last.columns a η y η - tensor f (B *ᵥ η) = tensor f (M *ᵥ η) := by
      apply LinearMap.ext
      intro u
      change block a η y u *ᵥ η - (f ⬝ᵥ u) • (B *ᵥ η) = (f ⬝ᵥ u) • (M *ᵥ η)
      rw [← smul_mulVec,← sub_mulVec]
      exact (precise hy hz B u).2
    apply simple_injective A hf
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (eq ▸ hB y f hy η)
  let w := z - a.toCoefficients.beta M
  have wn : w ≠ 0 := by
    intro e
    have m : a.toCoefficients.beta M ∈ B0 a η := ⟨_,Twins.into nil,rfl⟩
    rw [← sub_eq_zero.mp e] at m
    exact qn (hz.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr m))
  refine ⟨w,wn,?_⟩
  rintro u _ ⟨y,hy,rfl⟩
  obtain ⟨g,hg⟩ := (strands_iff A.base.data.win.prep qn y).mp hy
  change words a η u * y ∈ _
  rw [(precise hg hz B u).1]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (small ?_ ?_))
    (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
  · rw [(precise hg hz B u).2,show (a.toCoefficients.beta.leftInverse z - B) *ᵥ η = 0 from nil,smul_zero]
  intro b
  refine ⟨⟨_,hB y g hg b⟩,?_⟩
  rw [sub_mulVec,smul_mulVec]
  rfl

omit A [IsAlgClosed K] in
theorem small_six (p : Prepared a η) {u : V K} (drop : finrank K (evalAt D u).range ≤ 2) :
    finrank K (smallCode a η (coordinateOrthogonal (evalAt D u).range)) ≤ 6 := by
  let L := coordinateOrthogonal (evalAt D u).range
  apply ((Submodule.finrank_map_le (a.betaOnLinearInto (coordinateHyperplane η))
    (smallRows η L)).trans (smallRows_dim η p.hη L)).trans
  unfold L
  rw [finrank_coordinateOrthogonal,Fintype.card_fin]
  exact (show ∀ n : ℕ,n ≤ 2 → (4-(4-n))*3 ≤ 6 by omega) _ drop

end Restricted
end
end Length39.FiveJump
#print axioms Length39.FiveJump.Restricted.correction
