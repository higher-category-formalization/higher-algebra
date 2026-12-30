module

public import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
public import HigherToposTheory.Chapter2.SimplicialJoinPushouts
-- The case split for mixed simplices and the product of a left anodyne
-- map with a fixed simplicial set are private in the pinned libraries.
import all HigherAlgebra.SimplicialSet.JoinSimplices
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter4.DiagramDecompositionSimplexJoin
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexUnions

/-!
# Matching faces of a joined prism

For a subcomplex `U` of `A`, consider a cell `(A × Δ[i]) ⋆ (D × Δ[r])`. Its left matching
face comes from `U` or from a proper face of the prefix simplex. When the suffix has
positive dimension, the right matching face comes from its initial horn. The two
membership tests `join_edge_iff` and `join_side_iff` identify the omitted parameter
values on the corresponding blocks of vertices.

For a positive-dimensional suffix, the inclusion of the union is inner anodyne by
HTT 2.1.2.7 and 2.1.2.3. Thus an inner fibration admits a lift over the cell once
the data on both matching faces are given. This is the step before the final cell
in the prism argument of HA B.1.9.
-/

open CategoryTheory Limits Opposite SSet MonoidalCategory
open HigherToposTheory (simplicialJoin simplicialJoinInl simplicialJoinInr simplicialJoinBifunctor
  simplicialJoinInl_naturality simplicialJoinInr_naturality simplicialJoin_isPushout)
open CartesianMonoidalCategory (fst snd)
open AugmentedSimplexCategory (inl' inr')
open LeanFormalizations.Quasicategories (leftAnodyneExtensions simplicialJoinColor
  simplicialJoinInl_color simplicialJoinInr_color simplicialJoinColor_naturality
  isPullback_simplicialJoinInl_color isPullback_simplicialJoinInr_color)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.SimplicialSet.JoinPrism
noncomputable section

section Cell

variable {A : SSet.{u}} (U : A.Subcomplex) (D : SSet.{u}) (i r : ℕ)

/-- Include the union of the part over U and the boundary of the prefix simplex. -/
public abbrev edge := (U.unionProd (SSet.boundary.{u} i)).ι

/-- The parameterized initial horn of the positive-dimensional suffix. -/
public abbrev side := D ◁ (SSet.horn.{u} (r + 1) 0).ι

/-- The matching locus in the cell with prefix length i and suffix length r + 1. -/
@[expose] public def hornUnion : (simplicialJoin (A ⊗ Δ[i]) (D ⊗ Δ[r + 1])).Subcomplex :=
  Subcomplex.range (simplicialJoinBifunctor.map (edge U i ×ₘ 𝟙 (D ⊗ Δ[r + 1]))) ⊔
    Subcomplex.range (simplicialJoinBifunctor.map (𝟙 (A ⊗ Δ[i]) ×ₘ side D r))

private theorem hornUnion_inner : SSet.innerAnodyneExtensions (hornUnion U D i r).ι := by
  have hl : leftAnodyneExtensions (side D r) := by
    apply HigherToposTheory.leftAnodyneExtensions_tensorParameter
    intro X Y p hp
    exact hp _ (.intro 0 (Fin.pos_iff_ne_zero.mpr (by simp)))
  have : Mono (side D r) := by
    change Mono ((tensorLeft D).map (SSet.horn (r + 1) 0).ι)
    infer_instance
  exact HigherToposTheory.innerAnodyneExtensions_of_isPushout_join_leftAnodyne (edge U i)
    (side D r) ((HigherToposTheory.isLeftAnodyne_iff_leftAnodyneExtensions _).2 hl)
    (simplicialJoin_isPushout (edge U i) (side D r) (Q := hornUnion U D i r) rfl).flip
    (Subcomplex.lift_ι _ _) (Subcomplex.lift_ι _ _)

/-- A map to W on the two matching faces extends over the cell above any
specified map to S. -/
public theorem extend_hornUnion {W S : SSet.{u}} (p : W ⟶ S) [InnerFibration p]
    (f : (hornUnion U D i r : SSet.{u}) ⟶ W)
    (q : simplicialJoin (A ⊗ Δ[i]) (D ⊗ Δ[r + 1]) ⟶ S)
    (hf : f ≫ p = (hornUnion U D i r).ι ≫ q) :
    ∃ l, (hornUnion U D i r).ι ≫ l = f ∧ l ≫ p = q := by
  let sq : CommSq f (hornUnion U D i r).ι p q := ⟨hf⟩
  have : sq.HasLift := (hornUnion_inner U D i r p (mem_innerFibrations p)).sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end Cell

section Left

variable {K A D : SSet.{u}} {n : ℕ}

/-- The image of a joined map restricted to the left factor is exactly its
original image. The right factor may also change. -/
private theorem left_factor {T : SSet.{u}} (i : K ⟶ A) (j : T ⟶ D) {V : SSet.{u}}
    (z : V ⟶ simplicialJoin K T) (x : V ⟶ A)
    (h : z ≫ simplicialJoinBifunctor.map (i ×ₘ j) = x ≫ simplicialJoinInl A D) :
    ∃ k : V ⟶ K, k ≫ simplicialJoinInl K T = z ∧ k ≫ i = x := by
  let sq := isPullback_simplicialJoinInl_color K T
  have hc : z ≫ simplicialJoinColor K T =
      (x ≫ stdSimplex.isTerminalObj₀.from A) ≫ stdSimplex.δ (1 : Fin 2) := by
    erw [← simplicialJoinColor_naturality i j, ← Category.assoc, h, Category.assoc, Category.assoc]
    exact congrArg (x ≫ ·) (isPullback_simplicialJoinInl_color A D).w
  let k := sq.lift z _ hc
  have hk : k ≫ simplicialJoinInl K T = z := sq.lift_fst _ _ _
  have : Mono (simplicialJoinInl A D) :=
    (isPullback_simplicialJoinInl_color A D).mono_fst_of_mono
  refine ⟨k, hk, (cancel_mono (simplicialJoinInl A D)).mp ?_⟩
  rw [Category.assoc, ← simplicialJoinInl_naturality i j, ← Category.assoc, hk, h]

/-- A simplex lifts through i ⋆ D if all its left faces lift through i. -/
private theorem lift_left (i : K ⟶ A) (w : (Δ[n] : SSet.{u}) ⟶ simplicialJoin A D)
    (h : ∀ {p : ℕ} (v : ⦋p⦌ ⟶ ⦋n⦌) (x : (Δ[p] : SSet.{u}) ⟶ A),
      stdSimplex.map v ≫ w = x ≫ simplicialJoinInl A D → ∃ a, a ≫ i = x) :
    ∃ t, t ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 D) = w := by
  have hl := simplicialJoinInl_naturality i (𝟙 D)
  have hr := (simplicialJoinInr_naturality i (𝟙 D)).trans (Category.id_comp _)
  cases joinCases w with
  | inl x =>
    obtain ⟨a, ha⟩ := h (𝟙 _) x (by rw [CategoryTheory.Functor.map_id, Category.id_comp])
    exact ⟨a ≫ simplicialJoinInl _ _, by rw [Category.assoc, hl, ← Category.assoc, ha]⟩
  | inr y => exact ⟨y ≫ simplicialJoinInr _ _, by rw [Category.assoc, hr]⟩
  | @mixed p q w x y h₁ h₂ =>
    obtain ⟨a, ha⟩ := h _ x h₁
    obtain ⟨z, ⟨zl, zr⟩, _⟩ := uniqueMixedSimplices_simplicialJoin K D a y
    refine ⟨z, (uniqueMixedSimplices_simplicialJoin A D x y).unique ⟨?_, ?_⟩ ⟨h₁, h₂⟩⟩
    · rw [← Category.assoc, zl, Category.assoc, hl, ← Category.assoc, ha]
    · rw [← Category.assoc, zr, Category.assoc, hr]

variable {X Y : SSet.{u}} {i : ℕ}

private abbrev Along (U : A.Subcomplex) (z : (simplicialJoin A D) _⦋n⦌) : Prop :=
  z ∈ Set.range ((simplicialJoinBifunctor.map (U.ι ×ₘ 𝟙 D)).app (op ⦋n⦌))

private theorem along_of_faces (U : A.Subcomplex) (z : (simplicialJoin A D) _⦋n⦌)
    (h : ∀ {p : ℕ} (v : ⦋p⦌ ⟶ ⦋n⦌) (x : A _⦋p⦌),
      (simplicialJoin A D).map v.op z = (simplicialJoinInl A D).app _ x →
      x ∈ U.obj (op ⦋p⦌)) : Along U z := by
  suffices ∃ t, t ≫ simplicialJoinBifunctor.map (U.ι ×ₘ 𝟙 D) = SSet.yonedaEquiv.symm z by
    obtain ⟨t, ht⟩ := this
    exact ⟨SSet.yonedaEquiv t, by rw [← SSet.yonedaEquiv_comp, ht, Equiv.apply_symm_apply]⟩
  apply lift_left
  intro p v x hx
  have hx' := congrArg SSet.yonedaEquiv hx
  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at hx'
  let a : (U : SSet.{u}) _⦋p⦌ := ⟨SSet.yonedaEquiv x, h v _ hx'⟩
  refine ⟨SSet.yonedaEquiv.symm a, ?_⟩
  rw [SSet.yonedaEquiv_symm_comp]
  exact Equiv.symm_apply_apply _ _

private theorem face_of_along {U : A.Subcomplex} {z : (simplicialJoin A D) _⦋n⦌}
    (h : Along U z) {p : ℕ} (v : ⦋p⦌ ⟶ ⦋n⦌) (x : A _⦋p⦌)
    (hx : (simplicialJoin A D).map v.op z = (simplicialJoinInl A D).app _ x) :
    x ∈ U.obj (op ⦋p⦌) := by
  obtain ⟨w, rfl⟩ := h
  rw [← NatTrans.naturality_apply] at hx
  obtain ⟨k, _, hk⟩ := left_factor U.ι (𝟙 D)
    (SSet.yonedaEquiv.symm ((simplicialJoin _ D).map v.op w)) (SSet.yonedaEquiv.symm x)
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hx])
  have hy := congrArg SSet.yonedaEquiv hk
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hy
  rw [← hy]
  exact (SSet.yonedaEquiv k).2

-- Pulling back the condition on the left only changes the left subcomplex.
private theorem along_preimage (U : A.Subcomplex)
    (f : X ⟶ A) (g : Y ⟶ D) (z : (simplicialJoin X Y) _⦋n⦌) :
    Along (U.preimage f) z ↔ Along U ((simplicialJoinBifunctor.map (f ×ₘ g)).app _ z) := by
  constructor
  · intro hz
    apply along_of_faces
    intro p v x hx
    rw [← NatTrans.naturality_apply] at hx
    obtain ⟨k, hk, e⟩ := left_factor f g
      (SSet.yonedaEquiv.symm ((simplicialJoin X Y).map v.op z)) (SSet.yonedaEquiv.symm x)
      (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hx])
    have he := congrArg SSet.yonedaEquiv e
    have eq := congrArg SSet.yonedaEquiv hk
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at he eq
    rw [← he]
    exact face_of_along hz v (SSet.yonedaEquiv k) eq.symm
  · intro hz
    apply along_of_faces
    intro p v x hx
    refine face_of_along hz v (f.app _ x) ?_
    rw [← NatTrans.naturality_apply, hx, ← NatTrans.comp_app_apply,
      simplicialJoinInl_naturality, NatTrans.comp_app_apply]

-- Index the part over U by none and the codimension-one faces by their omitted vertex.
private def parts (U : A.Subcomplex) (i : ℕ) :
    Option (Fin (i + 1)) → (A ⊗ (Δ[i] : SSet.{u})).Subcomplex :=
  fun x ↦ x.elim (U.preimage (fst A Δ[i]))
    (fun t ↦ (stdSimplex.face {t}ᶜ).preimage (snd A Δ[i]))

private theorem joined_parts (U : A.Subcomplex) (i : ℕ) :
    U.unionProd (boundary.{u} i) = ⨆ k, parts U i k := by
  ext d z
  refine (Subcomplex.mem_unionProd_iff U (boundary i) z).trans ?_
  rw [boundary_eq_iSup,
    Subfunctor.iSup_obj, Subfunctor.iSup_obj, Set.mem_iUnion, Set.mem_iUnion]
  constructor
  · rintro (⟨t, h⟩ | h)
    · exact ⟨some t, h⟩
    · exact ⟨none, h⟩
  · rintro ⟨_ | t, h⟩
    · exact Or.inr h
    · exact Or.inl ⟨t, h⟩

private theorem along_iSup {ι : Type*} [Nonempty ι] (V : ι → A.Subcomplex)
    (z : (simplicialJoin A D) _⦋n⦌) :
    Along (⨆ k, V k) z ↔ ∃ k, Along (V k) z := by
  have eq : Subcomplex.range (simplicialJoinBifunctor.map ((⨆ k, V k).ι ×ₘ 𝟙 D)) =
      ⨆ k, Subcomplex.range (simplicialJoinBifunctor.map ((V k).ι ×ₘ 𝟙 D)) :=
    LeanFormalizations.Quasicategories.simplicialJoin_range_iSup_left D V
  change z ∈ (Subcomplex.range _).obj _ ↔ _
  rw [eq, Subfunctor.iSup_obj, Set.mem_iUnion]
  rfl

private theorem missing_left (t : Fin (i + 1))
    (z : (simplicialJoin (A ⊗ Δ[i]) D) _⦋n⦌) :
    Along ((stdSimplex.face {t}ᶜ).preimage (snd A Δ[i])) z ↔
      ∀ (v : ⦋0⦌ ⟶ ⦋n⦌) (y : (A ⊗ (Δ[i] : SSet.{u})) _⦋0⦌),
        (simplicialJoin (A ⊗ Δ[i]) D).map v.op z =
          (simplicialJoinInl (A ⊗ Δ[i]) D).app (op ⦋0⦌) y →
        stdSimplex.obj₀Equiv y.2 ≠ t := by
  constructor
  · intro h v y hy
    have h₀ : y.2 ∈ (stdSimplex.face {t}ᶜ).obj (op ⦋0⦌) := face_of_along h v y hy
    have h₁ := (stdSimplex.mem_face_iff _ _).mp h₀ 0
    rw [Finset.mem_compl, Finset.mem_singleton] at h₁
    exact h₁
  · intro h
    apply along_of_faces
    intro p a x hx
    change x.2 ∈ (stdSimplex.face {t}ᶜ).obj _
    rw [stdSimplex.mem_face_iff]
    intro b
    rw [Finset.mem_compl, Finset.mem_singleton]
    let j := SimplexCategory.const ⦋0⦌ ⦋p⦌ b
    exact h (j ≫ a) ((A ⊗ (Δ[i] : SSet.{u})).map j.op x) (by
      rw [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, hx,
        NatTrans.naturality_apply])

/-- A left boundary in the join either comes from U or omits one common height
on all left vertices. The whole right factor lies in every joined face. -/
public theorem join_edge_iff (U : A.Subcomplex) (D : SSet.{u}) (i r : ℕ)
    {n : ℕ} (z : (simplicialJoin (A ⊗ Δ[i]) (D ⊗ Δ[r])) _⦋n⦌) :
    z ∈ Set.range ((simplicialJoinBifunctor.map (edge U i ×ₘ 𝟙 (D ⊗ Δ[r]))).app (op ⦋n⦌)) ↔
      (simplicialJoinBifunctor.map (fst A Δ[i] ×ₘ fst D Δ[r])).app (op ⦋n⦌) z ∈
        Set.range ((simplicialJoinBifunctor.map (U.ι ×ₘ 𝟙 D)).app (op ⦋n⦌)) ∨
      ∃ t : Fin (i + 1), ∀ (v : ⦋0⦌ ⟶ ⦋n⦌) (y : (A ⊗ (Δ[i] : SSet.{u})) _⦋0⦌),
        (simplicialJoin (A ⊗ Δ[i]) (D ⊗ Δ[r])).map v.op z =
          (simplicialJoinInl (A ⊗ Δ[i]) (D ⊗ Δ[r])).app (op ⦋0⦌) y →
          stdSimplex.obj₀Equiv y.2 ≠ t := by
  change Along (U.unionProd (boundary.{u} i)) z ↔ _
  rw [joined_parts, along_iSup]
  have h₀ := along_preimage U (fst A Δ[i]) (fst D Δ[r]) z
  constructor
  · rintro ⟨_ | t, ht⟩
    · exact Or.inl (h₀.mp ht)
    · exact Or.inr ⟨t, (missing_left t z).mp ht⟩
  · rintro (h | ⟨t, h⟩)
    · exact ⟨none, h₀.mpr h⟩
    · exact ⟨some t, (missing_left t z).mpr h⟩

end Left

section Right

variable {X Y Y' D : SSet.{u}} {n r : ℕ}

/-- A simplex lifts to the smaller join if each of its wholly right faces lifts.
For a mixed simplex it suffices to lift the entire back face. -/
private theorem join_right_of_faces (j : Y' ⟶ Y) (z : (simplicialJoin X Y) _⦋n⦌)
    (faces : ∀ (m : ℕ) (a : ⦋m⦌ ⟶ ⦋n⦌) (y : Y _⦋m⦌),
      (simplicialJoin X Y).map a.op z = (simplicialJoinInr X Y).app _ y →
      y ∈ Set.range (j.app _)) :
    z ∈ Set.range ((simplicialJoinBifunctor.map (𝟙 X ×ₘ j)).app (op ⦋n⦌)) := by
  have hl := (simplicialJoinInl_naturality (𝟙 X) j).trans (Category.id_comp _)
  have hr := simplicialJoinInr_naturality (𝟙 X) j
  obtain ⟨t, rfl⟩ := yonedaEquiv.surjective z
  cases joinCases t with
  | inl x =>
    refine ⟨yonedaEquiv (x ≫ simplicialJoinInl X Y'), ?_⟩
    rw [← yonedaEquiv_comp, Category.assoc, hl]
  | inr y =>
    obtain ⟨k, hk⟩ := faces n (𝟙 _) (yonedaEquiv y) (by
      rw [op_id, Functor.map_id_apply, yonedaEquiv_comp])
    refine ⟨yonedaEquiv (yonedaEquiv.symm k ≫ simplicialJoinInr X Y'), ?_⟩
    rw [← yonedaEquiv_comp, Category.assoc, hr, ← Category.assoc, yonedaEquiv_symm_comp, hk,
      Equiv.symm_apply_apply]
  | @mixed p q _ x y h₁ h₂ =>
    have h := congrArg SSet.yonedaEquiv h₂
    rw [← yonedaEquiv_naturality, yonedaEquiv_comp] at h
    obtain ⟨k, hk⟩ := faces q _ _ h
    obtain ⟨w, ⟨w₁, w₂⟩, -⟩ := uniqueMixedSimplices_simplicialJoin X Y' x (yonedaEquiv.symm k)
    refine ⟨yonedaEquiv w, ?_⟩
    rw [← yonedaEquiv_comp]
    apply congrArg SSet.yonedaEquiv
    refine (uniqueMixedSimplices_simplicialJoin X Y x y).unique ⟨?_, ?_⟩ ⟨h₁, h₂⟩
    · rw [← Category.assoc, w₁, Category.assoc, hl]
    · rw [← Category.assoc, w₂, Category.assoc, hr, ← Category.assoc, yonedaEquiv_symm_comp, hk,
        Equiv.symm_apply_apply]

/-- The two inclusions of a simplicial join have disjoint images in every degree. -/
public theorem disjoint (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    (simplicialJoinInl X Y).app _ x ≠ (simplicialJoinInr X Y).app _ y := by
  intro h
  have e := congrArg (fun w ↦ (simplicialJoinColor X Y).app (op ⦋n⦌) w) h
  change (LeanFormalizations.Quasicategories.simplicialJoinInl X Y ≫
      simplicialJoinColor X Y).app _ x =
    (LeanFormalizations.Quasicategories.simplicialJoinInr X Y ≫
      simplicialJoinColor X Y).app _ y at e
  rw [simplicialJoinInl_color, simplicialJoinInr_color, stdSimplex.δ_one_eq_const,
    stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const] at e
  have he := congrArg (fun w : Δ[1] _⦋n⦌ ↦ w 0) e
  exact absurd he (by change (0 : Fin 2) ≠ 1; decide)

private theorem missing_vertex {t : Fin (r + 1 + 1)} (w : (D ⊗ Δ[r + 1]) _⦋n⦌)
    (hw : t ∉ Set.range ⇑w.2) (v : ⦋0⦌ ⟶ ⦋n⦌) (y : (D ⊗ Δ[r + 1]) _⦋0⦌)
    (h : (simplicialJoin X _).map v.op ((simplicialJoinInr X _).app _ w) =
      (simplicialJoinInr X _).app _ y) : stdSimplex.obj₀Equiv y.2 ≠ t := by
  rw [← NatTrans.naturality_apply] at h
  let : Mono (simplicialJoinInr X (D ⊗ Δ[r + 1])) :=
    (isPullback_simplicialJoinInr_color _ _).mono_fst_of_mono
  obtain rfl := (mono_iff_injective ((simplicialJoinInr X (D ⊗ Δ[r + 1])).app _)).1
    inferInstance h
  exact fun e ↦ hw ⟨v.toOrderHom 0, e⟩

private theorem factor_vertex (p q : ℕ) (v : ⦋0⦌ ⟶ ⦋p + q + 1⦌) :
    (∃ a : ⦋0⦌ ⟶ ⦋p⦌, v = a ≫ inl' ⦋p⦌ ⦋q⦌) ∨
    (∃ b : ⦋0⦌ ⟶ ⦋q⦌, v = b ≫ inr' ⦋p⦌ ⦋q⦌) := by
  rcases HigherToposTheory.DiagramDecomposition.exists_inl'_or_inr' (a := p) (b := q)
      (v.toOrderHom 0) with ⟨i, hi⟩ | ⟨j, hj⟩
  · refine Or.inl ⟨SimplexCategory.const _ _ i, ?_⟩
    ext k : 3
    rw [Subsingleton.elim (α := Fin 1) k 0]
    exact hi.symm
  · refine Or.inr ⟨SimplexCategory.const _ _ j, ?_⟩
    ext k : 3
    rw [Subsingleton.elim (α := Fin 1) k 0]
    exact hj.symm

/-- The initial horn imposes one common omitted nonzero index throughout the right face. -/
public theorem join_side_iff (z : (simplicialJoin X (D ⊗ Δ[r + 1])) _⦋n⦌) :
    z ∈ Set.range ((simplicialJoinBifunctor.map (𝟙 X ×ₘ side D r)).app (op ⦋n⦌)) ↔
    ∃ t : Fin (r + 1 + 1), t ≠ 0 ∧
      ∀ (v : ⦋0⦌ ⟶ ⦋n⦌) (y : (D ⊗ Δ[r + 1]) _⦋0⦌),
        (simplicialJoin X _).map v.op z = (simplicialJoinInr X _).app (op ⦋0⦌) y →
        stdSimplex.obj₀Equiv y.2 ≠ t := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := yonedaEquiv.surjective z
    have hl := (simplicialJoinInl_naturality (𝟙 X) (side D r)).trans (Category.id_comp _)
    have hr := simplicialJoinInr_naturality (𝟙 X) (side D r)
    rw [← yonedaEquiv_comp]
    cases joinCases s with
    | inl x =>
      refine ⟨1, one_ne_zero, ?_⟩
      intro v y h
      rw [Category.assoc, hl, yonedaEquiv_comp, ← NatTrans.naturality_apply] at h
      exact (disjoint _ _ h).elim
    | inr w =>
      obtain ⟨t, ht, hw⟩ := (mem_horn_iff_notMem_range _ 0).mp (yonedaEquiv w).2.property
      rw [Category.assoc, hr, ← Category.assoc, yonedaEquiv_comp, yonedaEquiv_comp]
      exact ⟨t, ht, missing_vertex _ hw⟩
    | @mixed p q s x w h₁ h₂ =>
      obtain ⟨t, ht, hw⟩ := (mem_horn_iff_notMem_range _ 0).mp (yonedaEquiv w).2.property
      refine ⟨t, ht, ?_⟩
      intro v y h
      rcases factor_vertex p q v with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [op_comp, Functor.map_comp_apply, SSet.yonedaEquiv_naturality,
          ← Category.assoc, h₁, Category.assoc, hl, yonedaEquiv_comp,
          ← NatTrans.naturality_apply] at h
        exact (disjoint _ _ h).elim
      · rw [op_comp, Functor.map_comp_apply, SSet.yonedaEquiv_naturality,
          ← Category.assoc, h₂, Category.assoc, hr, ← Category.assoc,
          yonedaEquiv_comp, yonedaEquiv_comp] at h
        exact missing_vertex _ hw b y h
  · rintro ⟨t, ht, h⟩
    apply join_right_of_faces
    intro m a y hy
    refine ⟨(y.1, ⟨y.2, (mem_horn_iff_notMem_range _ 0).mpr ⟨t, ht, ?_⟩⟩), rfl⟩
    rintro ⟨k, hk⟩
    let v := SimplexCategory.const ⦋0⦌ ⦋m⦌ k
    exact h (v ≫ a) ((D ⊗ Δ[r + 1]).map v.op y) (by
      rw [op_comp, Functor.map_comp_apply, hy, NatTrans.naturality_apply]) hk

end Right

end

end HigherAlgebra.SimplicialSet.JoinPrism
