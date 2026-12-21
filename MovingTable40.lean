module

public import TwoCenter40

@[expose] public section

/-! Lifting through multiplication by the rank-drop row produces tables of matrices. Their evaluations are injective on the six-dimensional image. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {D : Submodule K (Maps K)}

structure MovingRow (a : Square K I) (η : V K) (S : Set (V K))
    (v : V K) (D : Submodule K (Maps K)) (r : V K) : Prop where
  setup : FixedJump a η S v D
  rn : r ≠ 0
  rank : ∀ f ∈ atRow S r, ∀ h : f ⬝ᵥ r = 0, 2 ≤ finrank K (rowQ a η f ⟨r,h⟩).ker
  many : 2 ≤ finrank K (defects a η (atRow S r) v)

namespace MovingRow
variable [Infinite K] (A : MovingRow a η S v D r)
include A

abbrev Y (a : Square K I) (η : V K) (S : Set (V K)) (r : V K) :=
  pool a η (atRow S r)

omit [Infinite K] in
theorem live : (atRow S r).Nonempty := by
  obtain ⟨g,hg,_⟩ := Band.strict_value (Q:=globalDefect a η) (v:=v) (S:=atRow S r) ⊥
    (by rw [finrank_bot];exact lt_of_lt_of_le (by decide : (0:ℕ) < 2) A.many)
  exact ⟨g,hg⟩

theorem high : 6 + finrank K (defects a η (atRow S r) v) ≤ finrank K (Y a η S r) :=
  pencil_slice A.setup.jump.band
    (by rw [global_ker A.setup.jump.window.prep.hη];exact Nat.add_right_cancel A.setup.jump.core)
    (coordinateHyperplane r) (Nat.add_right_cancel (hyper_dim _ A.rn)) A.live A.many

theorem largest : 6 ≤ finrank K ((Y a η S r).map (LinearMap.mulLeft K (words a η r))) := by
  let M := LinearMap.mulLeft K (words a η r)
  let X := Y a η S r
  let L := X ⊓ M.ker
  let Q := (B0 a η).mkQ
  have wn : words a η r ≠ 0 := fun h =>
    A.rn (words_injective _ _ A.setup.jump.window.prep.hη (h.trans (map_zero _).symm))
  have zero : (L ⊓ Q.ker : Submodule K (I → K)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact (A.setup.jump.window.prep.hnz _ (words_mem _ _ _) x
      ((Submodule.Quotient.mk_eq_zero _).mp hx.2) hx.1.2).resolve_left wn
  have le : L.map Q ≤ defects a η (atRow S r) v :=
    (Submodule.map_mono (show L ≤ X from inf_le_left)).trans
      (class_projection A.setup.jump.window.prep _ (fun g hg => A.setup.jump.good g hg.1))
  have dim := count_kernel Q L
  rw [zero,finrank_bot,add_zero] at dim
  exact (show ∀ a b c d : ℕ, b ≤ c → 6+c ≤ d → a+b=d → 6 ≤ a by omega)
    _ _ _ _ (dim.ge.trans (Submodule.finrank_mono le)) A.high (count_kernel M X)

theorem hit (z : Y a η S r) (u : V K) :
    ∃ w ∈ B0 a η, words a η r * w = words a η u * (words a η r * z.val) := by
  let Q := globalDefect a η
  let T := atRow S r
  have sub : Y a η S r ≤ (defects a η T v).comap (Q.flip u) := by
    apply iSup_le
    intro g x hx
    change Q x u ∈ defects a η T v
    rw [fibre_value _ _ _ hx v (A.setup.jump.good g.val g.property.1) u]
    exact Submodule.smul_mem _ _ ⟨x,fibre_in _ _ g.property hx,rfl⟩
  obtain ⟨g,hg⟩ := A.live
  have gr := (dotProduct_comm g r).trans (show r ⬝ᵥ g = 0 from hg.2)
  have eq := supported_projection A.setup.jump A.setup.fields.fixed hg.1
    (w:=⟨r,gr⟩) (fun e => A.rn (congrArg Subtype.val e)) (A.rank _ hg gr) A.many
  obtain ⟨x,hx,he⟩ := eq.ge (sub z.property)
  refine ⟨words a η u * z.val - x,?_,?_⟩
  · apply (Submodule.Quotient.mk_eq_zero _).mp
    change (B0 a η).mkQ (words a η u * z.val - x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr he.symm
  rw [mul_sub,show words a η r * x = 0 from hx.2,sub_zero,mul_left_comm]

omit A [Infinite K] in
def formula (a : Square K I) (η : V K) (S : Set (V K)) (r : V K) :
    Y a η S r →ₗ[K] Table K :=
  let B := B0 a η
  let M := (LinearMap.mulLeft K (words a η r)).domRestrict B
  let F := (betaRead a η).comp M.leftInverse
  let G : Y a η S r →ₗ[K] V K →ₗ[K] (I → K) :=
    { toFun := fun z => (LinearMap.mulRight K (words a η r * z.val)).comp (words a η)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro u
        change words a η u * (words a η r * (x.val+y.val)) =
          words a η u * (words a η r * x.val) + words a η u * (words a η r * y.val)
        rw [mul_add,mul_add]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro u
        change words a η u * (words a η r * (c • x.val)) =
          c • (words a η u * (words a η r * x.val))
        rw [mul_smul_comm,mul_smul_comm] }
  (F.compRight K).comp G

theorem law (z : Y a η S r) (u : V K) :
    words a η r * a.toCoefficients.beta (formula a η S r z u) =
      words a η u * (words a η r * z.val) ∧
      formula a η S r z u ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η) := by
  let M := (LinearMap.mulLeft K (words a η r)).domRestrict (B0 a η)
  have wn : words a η r ≠ 0 := fun h =>
    A.rn (words_injective _ _ A.setup.jump.window.prep.hη (h.trans (map_zero _).symm))
  have inj : Function.Injective M := (injective_iff_map_eq_zero _).mpr fun w h =>
    Subtype.ext ((A.setup.jump.window.prep.hnz _ (words_mem _ _ _) _ w.property h).resolve_left wn)
  obtain ⟨w,hw,e⟩ := A.hit z u
  have val : formula a η S r z u = betaRead a η ⟨w,hw⟩ := by
    change betaRead a η (M.leftInverse (words a η u * (words a η r * z.val))) = _
    rw [← e,show words a η r * w = M ⟨w,hw⟩ from rfl,
      LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
  rw [val,beta_read]
  exact ⟨e,read_into _ _ _⟩

end MovingRow

end
end Length39.Four
