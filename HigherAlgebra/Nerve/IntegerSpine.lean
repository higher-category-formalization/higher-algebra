module

public import HigherAlgebra.Nerve.Integers
public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-!
# The spine of the integers

The spine of the ordered set of integers is the subcomplex of the nerve formed by the simplices
`a₀ ≤ ⋯ ≤ a_d` with `a_d ≤ a₀ + 1`. It is the union of the edges `n ≤ n + 1`. A map from the spine
to a simplicial set is the same as a sequence of edges such that the end of each edge is the start
of the next one.

The inclusion of the spine in the nerve is inner anodyne, hence a categorical equivalence. The nerve
is the union of the simplices on the intervals from `-n` to `n`. When an interval of length `p` is
extended by an interval of length `q`, the new simplex is attached along the union of the two faces
of dimensions `p` and `q`, and the inclusion of this union is inner anodyne.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory Limits
open SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

/-- The integers of a simplex increase. -/
private theorem down_obj_le {d : ℕ} (x : intNerve.{u} _⦋d⦌) {i j : Fin (d + 1)} (h : i ≤ j) :
    (x.obj i).down ≤ (x.obj j).down :=
  ULift.down_le.2 (leOfHom (x.map (homOfLE h)))

/-- The spine of the integers: the simplices whose last vertex is at most one more than the first
vertex. -/
@[expose] def intSpine : (intNerve.{u}).Subcomplex where
  obj _ := {x | (x.obj (Fin.last _)).down ≤ (x.obj 0).down + 1}
  map g x hx := by
    have h₁ : (x.obj (g.unop.toOrderHom (Fin.last _))).down ≤ (x.obj (Fin.last _)).down :=
      ULift.down_le.2 (leOfHom (x.map (homOfLE (Fin.le_last _))))
    have h₂ : (x.obj 0).down ≤ (x.obj (g.unop.toOrderHom 0)).down :=
      ULift.down_le.2 (leOfHom (x.map (homOfLE (Fin.zero_le _))))
    exact h₁.trans (le_trans hx (add_le_add_left h₂ 1))

/-- A simplex is in the spine exactly when its last vertex is at most one more than its first
vertex. -/
theorem mem_intSpine_iff {d : ℕ} (x : intNerve.{u} _⦋d⦌) :
    x ∈ intSpine.obj (op ⦋d⦌) ↔ (x.obj (Fin.last d)).down ≤ (x.obj 0).down + 1 := Iff.rfl

/-! ### The inclusion of the spine -/

section Inclusion

/-- The simplex `a ≤ a + 1 ≤ ⋯ ≤ a + m`. -/
private def segment (a : ℤ) (m : ℕ) : (Δ[m] : SSet.{u}) ⟶ intNerve :=
  SSet.yonedaEquiv.symm (Monotone.functor (f := fun i : Fin (m + 1) ↦ ULift.up (a + (i : ℕ)))
    fun i j h ↦ ULift.up_le.2 (by have : (i : ℕ) ≤ j := h; omega))

private theorem segment_obj (a : ℤ) (m : ℕ) {d : ℕ} (s : (Δ[m] : SSet.{u}) _⦋d⦌)
    (i : Fin (d + 1)) : (((segment a m).app (op ⦋d⦌) s).obj i).down = a + (s i : ℕ) := rfl

private instance (a : ℤ) (m : ℕ) : Mono (segment.{u} a m) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with | _ d
  rw [mono_iff_injective]
  intro s t h
  refine stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
  have := congrArg (fun x ↦ (x.obj i).down) h
  simp only [segment_obj] at this
  omega

private theorem mem_range_segment (a : ℤ) (m : ℕ) {d : ℕ} (x : intNerve.{u} _⦋d⦌) :
    x ∈ (Subcomplex.range (segment a m)).obj (op ⦋d⦌) ↔
      a ≤ (x.obj 0).down ∧ (x.obj (Fin.last d)).down ≤ a + m := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [segment_obj, segment_obj]
    have := (s (Fin.last d)).isLt
    omega
  · rintro ⟨h₀, h₁⟩
    have k₀ (i) := down_obj_le x (Fin.zero_le i)
    have k₁ (i) := down_obj_le x (Fin.le_last i)
    refine ⟨stdSimplex.objMk ⟨fun i ↦ ⟨((x.obj i).down - a).toNat, by
        have := k₀ i; have := k₁ i; change _ < m + 1; omega⟩,
        fun i j hij ↦ Fin.mk_le_mk.2 (by have := down_obj_le x hij; omega)⟩, ?_⟩
    refine nerve.ext_of_isThin (funext fun i ↦ ULift.ext ?_)
    refine (segment_obj a m _ i).trans ?_
    change a + (((x.obj i).down - a).toNat : ℤ) = _
    have := k₀ i
    omega

/-- One step of the filtration. The simplex on the interval from `a` to `a + p + q` is attached to a
subcomplex that contains the simplices on the intervals from `a` to `a + p` and from `a + p` to
`a + p + q`. -/
private theorem innerAnodyneExtensions_step (a : ℤ) (p q : ℕ) {F G : (intNerve.{u}).Subcomplex}
    (h : F ≤ G) (h₁ : Subcomplex.range (segment a p) ≤ F)
    (h₂ : Subcomplex.range (segment (a + p) q) ≤ F)
    (hG : G = Subcomplex.range (segment a (p + q)) ⊔ F)
    (hF : ∀ d (x : intNerve.{u} _⦋d⦌), x ∈ F.obj (op ⦋d⦌) → x ∈ intSpine.obj (op ⦋d⦌) ∨
      x ∈ (Subcomplex.range (segment a p)).obj (op ⦋d⦌) ∨
        x ∈ (Subcomplex.range (segment (a + p) q)).obj (op ⦋d⦌)) :
    innerAnodyneExtensions (Subcomplex.homOfLE h) := by
  let σ := segment.{u} a (p + q)
  let A := segmentFace.{u} 0 p (p + q) ⊔ segmentFace p q (p + q)
  have hi : Subcomplex.range σ ⊓ F = A.image σ := by
    ext ⟨d⟩ x
    induction d using SimplexCategory.rec with | _ d
    constructor
    · rintro ⟨⟨s, rfl⟩, hx⟩
      refine ⟨s, ?_, rfl⟩
      have h₀ (i : Fin (d + 1)) : (s 0 : ℕ) ≤ s i :=
        Fin.le_def.1 (stdSimplex.monotone_apply s (Fin.zero_le i))
      have h₁ (i : Fin (d + 1)) : (s i : ℕ) ≤ s (Fin.last d) :=
        Fin.le_def.1 (stdSimplex.monotone_apply s (Fin.le_last i))
      have h₂ := Nat.lt_succ_iff.1 (s (Fin.last d)).isLt
      change _ ∨ _
      simp only [mem_segmentFace_iff]
      have hx := hF _ _ hx
      rw [mem_intSpine_iff, mem_range_segment, mem_range_segment, segment_obj, segment_obj] at hx
      by_cases hl : (s (Fin.last d) : ℕ) ≤ p
      · exact Or.inl fun i ↦ ⟨Nat.zero_le _, by have := h₁ i; omega⟩
      · exact Or.inr fun i ↦ ⟨by have := h₀ i; omega, by have := h₁ i; omega⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨s, rfl⟩, ?_⟩
      obtain hs | hs := hs
      · rw [mem_segmentFace_iff] at hs
        refine h₁ _ ((mem_range_segment _ _ _).2 ?_)
        rw [segment_obj, segment_obj]
        have := hs (Fin.last d)
        omega
      · rw [mem_segmentFace_iff] at hs
        refine h₂ _ ((mem_range_segment _ _ _).2 ?_)
        rw [segment_obj, segment_obj]
        have := hs (Fin.last d)
        have := hs 0
        omega
  have sq : Subcomplex.BicartSq (A.image σ) (Subcomplex.range σ) F G :=
    { sup_eq := hG.symm, inf_eq := hi }
  have : IsIso (A.toImage σ) := by
    have : Mono (A.toImage σ) := mono_of_mono_fac (Subcomplex.toImage_ι _ _)
    exact isIso_of_mono_of_epi _
  have h : innerAnodyneExtensions (Subcomplex.homOfLE (Subcomplex.image_le_range A σ)) := by
    refine (MorphismProperty.arrow_mk_iso_iff innerAnodyneExtensions ?_).1
      (innerAnodyneExtensions_segmentFace_sup p q)
    refine Arrow.isoMk (asIso (A.toImage σ)) (asIso (Subcomplex.toRange σ)) ?_
    apply (cancel_mono (Subcomplex.range σ).ι).1
    simp only [asIso_hom, Category.assoc, Subcomplex.toRange_ι]
    rfl
  exact MorphismProperty.of_isPushout sq.isPushout.flip h

private theorem range_segment_mono {a a' : ℤ} {m m' : ℕ} (h : a' ≤ a) (h' : a + m ≤ a' + m') :
    Subcomplex.range (segment.{u} a m) ≤ Subcomplex.range (segment a' m') := by
  rintro ⟨d⟩ x hx
  induction d using SimplexCategory.rec with | _ d
  rw [mem_range_segment] at hx ⊢
  omega

private theorem range_segment_one (a : ℤ) : Subcomplex.range (segment.{u} a 1) ≤ intSpine := by
  rintro ⟨d⟩ x hx
  induction d using SimplexCategory.rec with | _ d
  rw [mem_range_segment] at hx
  rw [mem_intSpine_iff]
  omega

private theorem segment_one (n : ℤ) :
    segment.{u} n 1 = intArrow n (n + 1) (Int.le_add_one le_rfl) :=
  intNerve_hom_ext fun x ↦ by
    rw [level_intArrow]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i
    · exact add_zero n
    · rfl

/-- The union of the spine and the simplex on the interval from `-n` to `n`. -/
private def filtration : ℕ →o (intNerve.{u}).Subcomplex where
  toFun n := intSpine ⊔ Subcomplex.range (segment (-n) (2 * n))
  monotone' _ _ h := sup_le_sup_left (range_segment_mono (by omega) (by omega)) _

private theorem innerAnodyneExtensions_filtration (n : ℕ) :
    innerAnodyneExtensions (Subcomplex.homOfLE (filtration.{u}.monotone (Nat.le_succ n))) := by
  let M : (intNerve.{u}).Subcomplex := intSpine ⊔ Subcomplex.range (segment (-n) (2 * n + 1))
  have h₁ : filtration n ≤ M := sup_le_sup_left (range_segment_mono le_rfl (by omega)) _
  have h₂ : M ≤ filtration (n + 1) :=
    sup_le_sup_left (range_segment_mono (by omega) (by omega)) _
  change innerAnodyneExtensions (Subcomplex.homOfLE h₁ ≫ Subcomplex.homOfLE h₂)
  refine MorphismProperty.comp_mem _ _ _ ?_ ?_
  · refine innerAnodyneExtensions_step (-n) (2 * n) 1 h₁ le_sup_right
      ((range_segment_one _).trans le_sup_left) ?_ ?_
    · change intSpine ⊔ _ = _ ⊔ (intSpine ⊔ _)
      rw [sup_left_comm, sup_eq_left.2 (range_segment_mono le_rfl (by omega))]
    · rintro d x (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · refine innerAnodyneExtensions_step (-(n + 1 : ℕ)) 1 (2 * n + 1) h₂
      ((range_segment_one _).trans le_sup_left)
      (le_trans (range_segment_mono (by omega) (by omega)) le_sup_right) ?_ ?_
    · change intSpine ⊔ _ = _ ⊔ (intSpine ⊔ _)
      rw [sup_left_comm]
      exact congrArg (intSpine ⊔ ·) (le_antisymm
        (le_trans (range_segment_mono le_rfl (by omega)) le_sup_left)
        (sup_le (range_segment_mono le_rfl (by omega))
          (range_segment_mono (by omega) (by omega))))
    · rintro d x (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (range_segment_mono (by omega) (by omega) _ h))

private theorem filtration_zero : filtration.{u} 0 = intSpine :=
  sup_eq_left.2 ((range_segment_mono (a' := 0) (m' := 1) (by simp) (by simp)).trans
    (range_segment_one 0))

private theorem iSup_filtration : ⨆ n, filtration.{u} n = ⊤ := by
  refine top_le_iff.1 ?_
  rintro ⟨d⟩ x -
  induction d using SimplexCategory.rec with | _ d
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  exact ⟨(-(x.obj 0).down).toNat + (x.obj (Fin.last d)).down.toNat,
    Or.inr ((mem_range_segment _ _ x).2 ⟨by omega, by omega⟩)⟩

/-- The inclusion of the spine in the nerve of the integers is inner anodyne. -/
theorem innerAnodyneExtensions_intSpine_ι : innerAnodyneExtensions intSpine.{u}.ι := by
  let U := filtration.{u}
  let c : innerAnodyneExtensions.TransfiniteCompositionOfShape ℕ
      (Subcomplex.homOfLE (le_iSup U 0)) :=
    { F := U.monotone.functor ⋙ Subcomplex.toSSetFunctor
      isoBot := Iso.refl _
      incl := _
      isColimit := isColimitOfPreserves Subcomplex.toSSetFunctor
        (CompleteLattice.colimitCocone U.monotone.functor).isColimit
      map_mem n _ := innerAnodyneExtensions_filtration n }
  have key {S S' : (intNerve.{u}).Subcomplex} (h : S ≤ S') (hS : S = intSpine) (hS' : S' = ⊤)
      (hW : innerAnodyneExtensions (Subcomplex.homOfLE h)) :
      innerAnodyneExtensions intSpine.{u}.ι := by
    subst hS hS'
    rw [← Subcomplex.homOfLE_ι h]
    have : IsIso (⊤ : (intNerve.{u}).Subcomplex).ι := (Subcomplex.topIso _).isIso_hom
    exact MorphismProperty.comp_mem _ _ _ hW (MorphismProperty.of_isIso _ _)
  exact key _ filtration_zero iSup_filtration
    (innerAnodyneExtensions.transfiniteCompositionsOfShape_le ℕ _ c.mem)

/-- The inclusion of the spine in the nerve of the integers is a categorical equivalence. -/
theorem categoricalEquivalences_intSpine_ι : categoricalEquivalences intSpine.{u}.ι :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
      innerAnodyneExtensions_intSpine_ι)

end Inclusion

/-! ### Maps from the spine -/

section Maps

/-- The edge `n ≤ n + 1` of the spine. -/
def intSpineEdge (n : ℤ) : (Δ[1] : SSet.{u}) ⟶ (intSpine.{u} : SSet.{u}) :=
  Subcomplex.lift (intArrow n (n + 1) (Int.le_add_one le_rfl))
    (segment_one n ▸ range_segment_one n)

/-- The edge `n ≤ n + 1` of the spine in the nerve. -/
@[reassoc (attr := simp)]
theorem intSpineEdge_ι (n : ℤ) :
    intSpineEdge.{u} n ≫ intSpine.ι = intArrow n (n + 1) (Int.le_add_one le_rfl) :=
  Subcomplex.lift_ι _ _

private theorem intSpineEdge_obj (n : ℤ) {d : ℕ} (s : (Δ[1] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (((intSpineEdge n).app (op ⦋d⦌) s).val.obj i).down = n + (s i : ℕ) := by
  have h : (((intArrow n (n + 1) (Int.le_add_one le_rfl)).app (op ⦋d⦌) s).obj i).down =
      n + (s i : ℕ) := by rw [← segment_one, segment_obj]
  exact h

/-- The position of the vertices of a simplex of the spine: a vertex has position `0` if it is equal
to the first vertex and position `1` otherwise. -/
private def position {d : SimplexCategoryᵒᵖ} (x : (intSpine.{u} : SSet.{u}).obj d) :
    (Δ[1] : SSet.{u}).obj d :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ if (x.val.obj i).down ≤ (x.val.obj 0).down then 0 else 1, fun i j h ↦ by
      have h₁ : (x.val.obj i).down ≤ (x.val.obj j).down :=
        ULift.down_le.2 (leOfHom (x.val.map (homOfLE h)))
      dsimp only
      split_ifs with h₂ h₃ h₃
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (h₁.trans h₃) h₂
      · exact le_rfl⟩)

private theorem position_apply {d : ℕ} (x : (intSpine.{u} : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    position x i = if (x.val.obj i).down ≤ (x.val.obj 0).down then 0 else 1 := rfl

private theorem down_obj_mem {d : ℕ} (x : (intSpine.{u} : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (x.val.obj 0).down ≤ (x.val.obj i).down ∧ (x.val.obj i).down ≤ (x.val.obj 0).down + 1 :=
  ⟨down_obj_le x.val (Fin.zero_le i), (down_obj_le x.val (Fin.le_last i)).trans x.property⟩

/-- Each simplex of the spine lies on the edge that starts at its first vertex. -/
private theorem intSpineEdge_position {d : ℕ} (x : (intSpine.{u} : SSet.{u}) _⦋d⦌) :
    (intSpineEdge (x.val.obj 0).down).app (op ⦋d⦌) (position x) = x := by
  refine Subtype.ext (nerve.ext_of_isThin (funext fun i ↦ ULift.ext ?_))
  refine (intSpineEdge_obj _ _ i).trans ?_
  have := down_obj_mem x i
  rw [position_apply]
  split_ifs with h
  · exact (add_zero _).trans (le_antisymm this.1 h)
  · exact le_antisymm (Int.add_one_le_iff.2 (not_le.1 h)) this.2

variable {X : SSet.{u}}

/-- A map from the spine is determined by its values on the edges `n ≤ n + 1`. -/
theorem intSpine_hom_ext {f g : (intSpine.{u} : SSet.{u}) ⟶ X}
    (h : ∀ n, intSpineEdge n ≫ f = intSpineEdge n ≫ g) : f = g := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with | _ d
  apply ConcreteCategory.hom_ext
  intro x
  have := ConcreteCategory.congr_hom
    (NatTrans.congr_app (h (x.val.obj 0).down) (op ⦋d⦌)) (position x)
  change f.app _ ((intSpineEdge _).app _ (position x)) =
    g.app _ ((intSpineEdge _).app _ (position x)) at this
  rwa [intSpineEdge_position] at this

/-- A sequence of edges such that the end of each edge is the start of the next one gives a map
from the spine. -/
theorem exists_intSpineEdge_comp_eq (e : ℤ → ((Δ[1] : SSet.{u}) ⟶ X))
    (he : ∀ n, stdSimplex.δ (0 : Fin 2) ≫ e n = stdSimplex.δ (1 : Fin 2) ≫ e (n + 1)) :
    ∃ F : (intSpine.{u} : SSet.{u}) ⟶ X, ∀ n, intSpineEdge n ≫ F = e n := by
  let F : (intSpine.{u} : SSet.{u}) ⟶ X :=
    { app d := ↾fun x ↦ (e (x.val.obj 0).down).app d (position x)
      naturality := by
        rintro ⟨d⟩ ⟨d'⟩ f
        induction d using SimplexCategory.rec with | _ d
        induction d' using SimplexCategory.rec with | _ d'
        apply ConcreteCategory.hom_ext
        intro x
        let y := (intSpine.{u} : SSet.{u}).map f x
        let g := f.unop.toOrderHom
        change (e (y.val.obj 0).down).app (op ⦋d'⦌) (position y) =
          X.map f ((e (x.val.obj 0).down).app (op ⦋d⦌) (position x))
        rw [← NatTrans.naturality_apply (e (x.val.obj 0).down)]
        have hg (i : Fin (d' + 1)) : (y.val.obj i).down = (x.val.obj (g i)).down := rfl
        have h₀ := down_obj_mem x (g 0)
        rw [← hg] at h₀
        by_cases h : (x.val.obj 0).down = (y.val.obj 0).down
        · rw [← h]
          apply congrArg ((e _).app (op ⦋d'⦌))
          refine stdSimplex.ext _ _ fun i ↦ ?_
          change position y i = position x (g i)
          rw [position_apply, position_apply, hg, h]
        · have hs : (y.val.obj 0).down = (x.val.obj 0).down + 1 := by omega
          have hy : position y = stdSimplex.const 1 0 (op ⦋d'⦌) :=
            stdSimplex.ext _ _ fun i ↦ by
              change position y i = 0
              have := down_obj_mem x (g i)
              rw [position_apply, hg i, ite_eq_left (by omega)]
          have hx : (Δ[1] : SSet.{u}).map f (position x) = stdSimplex.const 1 1 (op ⦋d'⦌) :=
            stdSimplex.ext _ _ fun i ↦ by
              change position x (g i) = 1
              have := (down_obj_mem y i).1
              rw [hg i] at this
              rw [position_apply, ite_eq_right (by omega)]
          rw [hy, hx, hs]
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app (he _) (op ⦋d'⦌))
            (stdSimplex.const 0 0 (op ⦋d'⦌))).symm }
  refine ⟨F, fun n ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  let x := (intSpineEdge.{u} n).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hx (i : Fin 2) : (x.val.obj i).down = n + (i : ℕ) := intSpineEdge_obj _ _ i
  have h₁ : position x = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
    refine stdSimplex.ext _ _ fun i ↦ ?_
    rw [position_apply, hx, hx]
    fin_cases i
    · simp; rfl
    · simp; rfl
  have h₂ : (x.val.obj 0).down = n := by simpa using hx 0
  change (e (x.val.obj 0).down).app (op ⦋1⦌) (position x) = _
  refine (congrArg _ h₁).trans ?_
  exact congrArg (fun k ↦ (e k).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) h₂

end Maps

end HigherAlgebra.Nerve
