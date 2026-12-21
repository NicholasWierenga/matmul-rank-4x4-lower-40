module

public import AtMostFive40
public import FiveChart40

@[expose] public section

/-! If five physical maps coexist with a dual span of size at most 26,
a clean label hyperplane provides an invertible reading. At a singular
point this forces all omitted labels to be pure readings. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace FiveMaps
open High39.Growth SixRow High39.Tests Length39.Projected Length39.Joint
open scoped Classical
variable {b : V K}

theorem twenty_three (hi : finrank K (planeValues a η) = 5) :
    23 ≤ finrank K (combined a η) := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  let Q := (probes a η).range
  let L := (diagonal K).range
  have dq : finrank K Q = 4 * finrank K (planeValues a η) := probe_size
  have dl : finrank K L = 4 := by
    unfold L
    rw [LinearMap.finrank_range_of_inj diagonal_inj];simp [V]
  have low : finrank K (planeValues a η) ≤ 6 := by omega
  have small : finrank K ↥(Q ⊓ L : Submodule K (Double K)) ≤ 1 := by
    by_cases bot : Q ⊓ L = ⊥
    · rw [bot,finrank_bot];decide
    obtain ⟨_,⟨hs,⟨s,rfl⟩⟩,hn⟩ := (Submodule.ne_bot_iff _).mp bot
    have sn : s ≠ 0 := fun e => hn (by rw [e,map_zero])
    have sub : Q ⊓ L ≤ Submodule.span K {diagonal K s} := by
      rintro _ ⟨ht,⟨t,rfl⟩⟩
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (overlap_line low s sn hs t ht)
      exact Submodule.mem_span_singleton.mpr ⟨c,by rw [← map_smul,hc]⟩
    have mono := Submodule.finrank_mono sub
    rw [finrank_span_singleton (show diagonal K s ≠ 0 from hn)] at mono
    exact mono
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Double K) Q L
  change 23 ≤ finrank K ↥(Q ⊔ L : Submodule K (Double K))
  omega

theorem wide [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (hi : finrank K (planeValues a η) = 5) (low : finrank K (dualTest a η).range ≤ 26)
    (hf : f ∈ S) : RegularAt a η f := by
  intro r rn hr
  by_contra! bad
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  obtain ⟨x,hx,y,hy,xn,out⟩ := Four.two_members _ bad
  have sub : combined a η ≤ (dualTest a η).range := combined_sub A.win.prep.hη
  have small : finrank K (a.toCoefficients.supportedTests (ZeroSet a η r)) ≤ 1 :=
    Four.row_supported_one rect A hf ⟨r,hr⟩ (fun e => rn (congrArg Subtype.val e))
  have lo := pair_bound rn (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy)
  have b := pair_cost a η r xn out
  have large := twenty_three hi
  have l := Submodule.finrank_mono (inf_le_inf_right (pairAt r x y).ker sub)
  have h := count_kernel (pairAt r x y) (combined a η)
  have k := count_kernel (pairAt r x y) (dualTest a η).range
  omega

theorem tight_at [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (hi : finrank K (planeValues a η) = 5) (low : finrank K (dualTest a η).range ≤ 26)
    (hf : f ∈ S) (rn : r ≠ 0) (rf : f ⬝ᵥ r = 0) (bn : b ≠ 0) (kill : response a η r b = 0) :
    1 ≤ Four.testNumber a η r ∧ ∀ i, words a η r i = 0 →
      dualTest a η (Pi.single i 1) ∈ combined a η := by
  obtain ⟨fn,c,J,R,_,rd,_⟩ := A.win.center f hf
  obtain ⟨u,hu⟩ := (chart_image f fn J R rd.core.hR rd.hf).ge
    (show r ∈ coordinateHyperplane f from rf)
  have un : u ≠ 0 := fun h => rn (hu.symm.trans (by rw [h,map_zero]))
  have lower := evaluation_three rd A.size un bn
  change 3 ≤ finrank K ((dualTest (a.rescale c) η).range.map (readAt (J.vecMulLinear u) b)) at lower
  rw [same_dual,hu] at lower
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  have cap := wide A rect hi low hf r rn rf
  obtain ⟨dim,sub⟩ := tight (K:=K) (X:=Double K) (Z:=V K) (readAt r b)
    (combined a η) (dualTest a η).range (combined_sub A.win.prep.hη)
    (combined_size hi _ cap) low (combined_row rn kill) lower
  constructor
  · let U := evaluatedDual a η r b
    have pos : 1 ≤ finrank K (coordinateOrthogonal U) := by
      rw [finrank_coordinateOrthogonal,Fintype.card_fin,show finrank K U = 3 from dim]
    obtain ⟨p,hp,pn⟩ := (coordinateOrthogonal U).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp pos)
    apply Submodule.one_le_finrank_iff.mpr
    exact (Submodule.ne_bot_iff _).mpr ⟨_,supported_at p hp,fun e =>
      not_or.mpr ⟨pn,bn⟩ ((outerProduct_eq_zero_iff _ _).mp e)⟩
  intro i zi
  apply sub
  refine ⟨⟨_,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
  rw [atom,zi,zero_smul]

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

theorem read [Infinite K] (A : Data a η S n) 
    (rect : RectBound K 3 33) (hf : f ∈ S) (gen : PairFree a η f)
    (low : finrank K (dualTest a η).range ≤ 26)
    (hi : finrank K (planeValues a η) = 5) (i : I)
    (mem : dualTest a η (Pi.single i 1) ∈ combined a η) : Reads a η i := by
  let prep := A.win.prep
  obtain ⟨_,⟨R,rfl⟩,_,⟨s,rfl⟩,e⟩ := Submodule.mem_sup.mp mem
  have val (v x : V K) :
      R (normalizedRead a η v x) + (s ⬝ᵥ x) • v = words a η v i • (x ᵥ* a.W i) := by
    have eq := congrArg (readAt v x) e
    rw [map_add,atom] at eq
    exact eq
  have zero : s = 0 := by
    by_contra sn
    obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ sn
    have sub : cutRows a η i ≤ R.range := by
      intro u hu
      have b := val u x
      rw [dotProduct_comm,hx,one_smul,show words a η u i = 0 from hu,zero_smul] at b
      exact ⟨-(normalizedRead a η u x),by rw [map_neg,eq_neg_of_add_eq_zero_left b,neg_neg]⟩
    have wide := Submodule.finrank_mono sub
    rw [cut_size prep] at wide
    obtain ⟨w,wn,van,empty⟩ := Four.clean_cut rect A hf gen i
    let v := w.val
    have vn : v ≠ 0 := fun e => wn (Subtype.ext e)
    have cap : finrank K (response a η v).ker ≤ 0 := by
      by_contra! high
      obtain ⟨x,hx,xn⟩ := (response a η v).ker.ne_bot_iff.mp
        (Submodule.one_le_finrank_iff.mp high)
      have l := (tight_at A rect hi low hf vn w.property xn (LinearMap.mem_ker.mp hx)).1
      change 1 ≤ Four.testNumber a η w.val at l
      omega
    let H := coordinateHyperplane s
    let T := (normalizedRead a η v).domRestrict H
    have into : T.range ≤ R.ker := by
      rintro _ ⟨y,rfl⟩
      have b := val v y.val
      rw [van,zero_smul,show s ⬝ᵥ y.val = 0 from y.property,zero_smul,add_zero] at b
      exact b
    have ker : T.ker.map H.subtype ≤ (response a η v).ker := by
      rw [← normal_kernel]
      rintro _ ⟨y,hy,rfl⟩
      exact hy
    have le := (Submodule.finrank_mono ker).trans cap
    rw [Submodule.finrank_map_subtype_eq] at le
    have lo := Submodule.finrank_mono into
    have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=H) (V₂:=planeValues a η) T
    have hH : finrank K H + 1 = 4 := hyper_dim _ sn
    have rd := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=planeValues a η) (V₂:=V K) R
    omega
  exact ⟨R,fun v x => by simpa only [zero,zero_dotProduct,zero_smul,add_zero] using val v x⟩


theorem quotient_rank (prep : Prepared a η) (full : finrank K (response a η r).ker ≤ 1)
    (d : finrank K (planeValues a η) = 5) (rn : r ≠ 0)
    (i : I) (hi : Reads a η i) (zi : words a η r i = 0) (si : words a η s i = 0) :
    finrank K (nextImage a η r s).range ≤ 1 := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let U := (normalizedRead a η r).range
  have small : finrank K (planeValues a η ⧸ U) ≤ 2 := by
    have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K) (V₂:=planeValues a η)
      (normalizedRead a η r)
    rw [normal_kernel,show finrank K (V K) = 4 by simp [V]] at eq

    have dim := (response a η r).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at dim
    unfold U
    rw [Submodule.finrank_quotient]
    omega
  by_contra! big
  have onto : Function.Surjective (nextImage a η r s) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (small.trans big)
  obtain ⟨T,hT⟩ := hi
  have kill (x : V K) : T (normalizedRead a η r x) = 0 := by rw [hT,zi,zero_smul]
  have zero (y : planeValues a η) : T y = 0 := by
    obtain ⟨x,hx⟩ := onto (U.mkQ y)
    have eq : U.mkQ (y - normalizedRead a η s x) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hx.symm
    have h := kills_image T kill _ eq
    rwa [map_sub,hT,si,zero_smul,sub_zero] at h
  obtain ⟨p,hp⟩ := unit_row prep
  apply (prep.hn i).2.2
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,map_zero]
  apply LinearMap.ext
  intro x
  have h := zero (normalizedRead a η p x)
  rw [hT,hp,Pi.one_apply,one_smul] at h
  exact h

theorem few [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (full : finrank K (response a η r).ker ≤ 1) (d : finrank K (planeValues a η) = 5)
    (rn : r ≠ 0) (read : ∀ i, words a η r i = 0 → Reads a η i)
    (i : I) (zi : words a η r i = 0) : (outsideClass a η r i).ncard ≤ 3 := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  obtain ⟨s,si,live⟩ := common_cut prep i
  let L := coordinateOrthogonal (nextImage a η r s).ker
  have low : finrank K L ≤ 1 := by
    unfold L
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    have e := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K)
      (V₂:=planeValues a η ⧸ (normalizedRead a η r).range) (nextImage a η r s)
    rw [show finrank K (V K) = 4 by simp [V]] at e
    have h := quotient_rank prep full d rn i (read i zi) zi si
    exact (show ∀ k j : ℕ, k + j = 4 → k ≤ 1 → 4-j ≤ 1 by omega) _ _ e h
  obtain ⟨H,hH,dh⟩ := extend_line L low
  apply off_line prep hr rn (fun _ h => h.1) H dh
  intro j hj
  apply (mem_matricesInto _ _).mpr
  exact le_trans ((mem_matricesInto _ _).mp (in_line j (read j hj.1) hj.1 (live j hj.2))) hH

theorem no_support [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (full : finrank K (response a η r).ker ≤ 1) (hi : finrank K (planeValues a η) = 5)
    (rn : r ≠ 0) (read : ∀ i, words a η r i = 0 → Reads a η i) :
    finrank K (a.toCoefficients.supportedTests (ZeroSet a η r)) = 0 := by
  apply Four.no_support
  intro p core
  by_contra pn
  let prep := A.win.prep
  let G := ZeroSet a η r
  have big : ¬ G.ncard ≤ 3 := fun h => pn (no_three a G h p core)
  obtain ⟨i,hi'⟩ := Set.nonempty_iff_ne_empty.mpr
    (show G ≠ ∅ from fun e => big (by rw [e,Set.ncard_empty];decide))
  obtain ⟨u,hu⟩ := unit_row prep
  have expr (j : I) (hj : words a η r j = 0) :
      (u ⬝ᵥ p) • pts a η j = p := by
    have small := few prep A.size full hi rn read j hj
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (on_axis prep j hj small pn core)
    have one : u ⬝ᵥ pts a η j = 1 := (words_apply _ _ _ _).symm.trans (congrFun hu j)
    have e : u ⬝ᵥ p = c := by rw [← hc,dotProduct_smul,one,smul_eq_mul,mul_one]
    rw [e,hc]
  have un : u ⬝ᵥ p ≠ 0 := fun h => pn ((expr i hi').symm.trans (by rw [h,zero_smul]))
  apply big
  apply Four.small_class rect A i hi'
  intro j hj v
  have eq := smul_right_injective (M:=V K) un ((expr i hi').trans (expr j hj).symm)
  rw [words_apply,words_apply,eq]



theorem impossible [IsAlgClosed K] (A : Data a η S n) (rect : RectBound K 3 33)
    (hi : finrank K (planeValues a η) = 5) (low : finrank K (dualTest a η).range ≤ 26) : False := by
  obtain ⟨U,op,ne,gen⟩ := pair_open A.win.prep
  obtain ⟨f,hf,hu⟩ := meet_open _ _ A.win.line op A.win.live ne
  obtain ⟨_,c,J,R,_,rd,_⟩ := A.win.center f hf
  obtain ⟨u,un,b,bn,kill⟩ := five_singular hi J
  have vn : u ᵥ* J ≠ 0 := fun h => un (rows_inj _ _ rd.core.hR (h.trans J.vecMulLinear.map_zero.symm))
  have hv : f ⬝ᵥ (u ᵥ* J) = 0 := by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
  obtain ⟨pos,all⟩ := tight_at A rect hi low hf vn hv bn kill
  have readers := fun i h => read A rect hf (gen _ hu) low hi i (all i h)
  have z := no_support A rect (wide A rect hi low hf _ vn hv) hi vn readers
  exact (by decide : ¬ (1:ℕ) ≤ 0) (pos.trans z.le)

end FiveMaps

theorem no_five_five [IsAlgClosed K] (A : Data a η S 5) (rect : RectBound K 3 33)
    (full : finrank K (fullZ a η) = 5) (hi : finrank K (planeValues a η) = 5) : False := by
  have cap := dual27 (a:=a) A.win.prep.hη A.size
  have h := no_dual_27 A rect (by omega) (by omega)
  exact FiveMaps.impossible A rect hi (Nat.le_of_lt_succ (lt_of_le_of_ne cap h))

end
end Length39
#print axioms Length39.no_five_five
