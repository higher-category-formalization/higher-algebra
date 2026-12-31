module

public import HigherAlgebra.Limits.RestrictionAlongInclusion
public import HigherAlgebra.Nerve.HomotopyDiagram
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter7.PosetConeCofinality
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import HigherAlgebra.Limits.KanExtensionGluing
import HigherAlgebra.Limits.PosetKanExtensions
import HigherAlgebra.Nerve.DiagramArrows
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.SplitCofibers
import HigherToposTheory.Chapter1.FinitePosetAttachment
import HigherToposTheory.Chapter7.PosetColimitTransitivity

/-!
# Colimits of split diagrams over lower sets

Let `P` be a finite partially ordered set, and let `F` be a functor from the opposite of `P` to a
stable quasicategory `C`. We call `F` split at `v` if there are objects `N q` of the homotopy
category of `C` with maps `N q ⟶ F q` such that `F v` is the coproduct of the objects `N q` for
`q ≥ v`.

If `F` is split at all elements `v > u` and if `F u` is the colimit of the values `F v` for `v > u`,
then `F u` is the coproduct of the objects `N q` for `q > u`
(`IsStable.nonempty_isColimit_cofan_of_forall_lt`). So this colimit of the quasicategory `C` is also
a colimit in the homotopy category.

For the proof we extend `F` to the lattice of all lower sets of the opposite of `P` by a left Kan
extension. The value at a lower set is obtained from the value at a smaller one by a pushout along
a split monomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open HigherAlgebra.Nerve HigherAlgebra.Quasicategories HigherAlgebra.Quasicategory
open HigherAlgebra.Stable
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open HigherToposTheory.AbelianSheafCohomology (homotopyCategoryFunctorNerveMapIso)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Limits

variable {C : SSet.{u}} [C.Quasicategory]

/-! ### Coproducts of families over subsets -/

section Sum

variable {P : Type v} {E : Type w} [Category.{u} E] {N : P → E} {S S' : P → Prop} {X Y : E}

/-- The maps `j p` for `p` in `S` present `X` as a coproduct. -/
private def IsSum (S : P → Prop) (X : E) (j : ∀ p, S p → (N p ⟶ X)) : Prop :=
  ∀ (V : E) (a : ∀ p, S p → (N p ⟶ V)), ∃! c : X ⟶ V, ∀ p hp, j p hp ≫ c = a p hp

private theorem isSum_iff {j : ∀ p, S p → (N p ⟶ X)} : IsSum S X j ↔
    Nonempty (IsColimit (Cofan.mk (f := fun p : {p // S p} ↦ N p) X fun p ↦ j p.1 p.2)) := by
  refine ⟨fun h ↦ ⟨Cofan.IsColimit.mk _ (fun s ↦ (h _ fun p hp ↦ s.inj ⟨p, hp⟩).choose)
    (fun s p ↦ (h _ fun p hp ↦ s.inj ⟨p, hp⟩).choose_spec.1 p.1 p.2) fun s m hm ↦
      (h _ fun p hp ↦ s.inj ⟨p, hp⟩).choose_spec.2 m fun p hp ↦ hm ⟨p, hp⟩⟩, fun ⟨h⟩ V a ↦ ?_⟩
  exact ⟨Cofan.IsColimit.desc h fun p ↦ a p.1 p.2,
    fun p hp ↦ Cofan.IsColimit.fac h _ (⟨p, hp⟩ : {p // S p}),
    fun c hc ↦ Cofan.IsColimit.hom_ext h _ _ fun p ↦
      (hc p.1 p.2).trans (Cofan.IsColimit.fac h (fun p ↦ a p.1 p.2) p).symm⟩

private theorem isSum_iff_of_iso {j : ∀ p, S p → (N p ⟶ X)} (e : X ≅ Y) {j' : ∀ p, S p → (N p ⟶ Y)}
    (h : ∀ p hp, j p hp ≫ e.hom = j' p hp) : IsSum S X j ↔ IsSum S Y j' := by
  refine forall_congr' fun V ↦ forall_congr' fun a ↦ (e.homFromEquiv (Z := V)).existsUnique_congr
    fun {c} ↦ forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_
  rw [← h, Category.assoc, Iso.homFromEquiv_apply, e.hom_inv_id_assoc]

private theorem IsSum.hom_ext {j : ∀ p, S p → (N p ⟶ X)} (h : IsSum S X j) {V : E} {a b : X ⟶ V}
    (hab : ∀ p hp, j p hp ≫ a = j p hp ≫ b) : a = b :=
  (h V fun p hp ↦ j p hp ≫ b).unique hab fun _ _ ↦ rfl

open scoped Classical in
private theorem exists_family {m : P} (hm : ¬ S' m) {V : E} (a : ∀ p, S' p → (N p ⟶ V))
    (b : N m ⟶ V) : ∃ c : ∀ p, (S' p ∨ p = m) → (N p ⟶ V),
      (∀ p hp, c p (.inl hp) = a p hp) ∧ c m (.inr rfl) = b :=
  ⟨fun p hp ↦ if h : S' p then a p h else eqToHom (congrArg N (hp.resolve_left h)) ≫ b,
    fun p hp ↦ dite_eq_left hp, by
      dsimp only
      rw [dite_eq_right hm, eqToHom_refl, Category.id_comp]⟩

/-- A coproduct over `S' ∪ {m}` is the coproduct of the one over `S'` and of `N m`. -/
private theorem IsSum.isColimit_binaryCofan {m : P} (hm : ¬ S' m) (hS : ∀ p, S p ↔ S' p ∨ p = m)
    {j' : ∀ p, S' p → (N p ⟶ X)} (h' : IsSum S' X j') {j : ∀ p, S p → (N p ⟶ Y)}
    (h : IsSum S Y j) {f : X ⟶ Y} (hf : ∀ p hp, j' p hp ≫ f = j p ((hS p).2 (.inl hp))) :
    Nonempty (IsColimit (BinaryCofan.mk f (j m ((hS m).2 (.inr rfl))))) := by
  have key {V : E} (a : X ⟶ V) (b : N m ⟶ V) :
      ∃ c : Y ⟶ V, f ≫ c = a ∧ j m ((hS m).2 (.inr rfl)) ≫ c = b := by
    obtain ⟨c, hc, hc'⟩ := exists_family hm (fun p hp ↦ j' p hp ≫ a) b
    obtain ⟨d, hd, -⟩ := h V fun p hp ↦ c p ((hS p).1 hp)
    exact ⟨d, h'.hom_ext fun p hp ↦ by rw [reassoc_of% hf p hp, hd, hc], (hd _ _).trans hc'⟩
  refine ⟨BinaryCofan.IsColimit.mk _ (fun a b ↦ (key a b).choose)
    (fun a b ↦ (key a b).choose_spec.1) (fun a b ↦ (key a b).choose_spec.2)
    fun a b c hc hc' ↦ h.hom_ext fun p hp ↦ ?_⟩
  obtain hp' | rfl := (hS p).1 hp
  · rw [← hf p hp', Category.assoc, Category.assoc, (key a b).choose_spec.1]
    exact congrArg (j' p hp' ≫ ·) hc
  · exact hc'.trans (key a b).choose_spec.2.symm

/-- The coproduct of a coproduct over `S'` and of `N m` is a coproduct over `S' ∪ {m}`. -/
private theorem IsSum.of_isColimit_binaryCofan {m : P} (hm : ¬ S' m)
    (hS : ∀ p, S p ↔ S' p ∨ p = m) {j' : ∀ p, S' p → (N p ⟶ X)} (h' : IsSum S' X j')
    {j : ∀ p, S p → (N p ⟶ Y)} {f : X ⟶ Y} (hf : ∀ p hp, j' p hp ≫ f = j p ((hS p).2 (.inl hp)))
    (h : IsColimit (BinaryCofan.mk f (j m ((hS m).2 (.inr rfl))))) : IsSum S Y j := by
  intro V a
  obtain ⟨b, hb, -⟩ := h' V fun p hp ↦ a p ((hS p).2 (.inl hp))
  let t := BinaryCofan.mk b (a m ((hS m).2 (.inr rfl)))
  refine ⟨h.desc t, fun p hp ↦ ?_, fun c hc ↦ ?_⟩
  · obtain hp' | rfl := (hS p).1 hp
    · rw [← hf p hp', Category.assoc, ← hb p hp']
      exact congrArg (j' p hp' ≫ ·) (h.fac _ ⟨.left⟩)
    · exact h.fac _ ⟨.right⟩
  · refine BinaryCofan.IsColimit.hom_ext h ((h'.hom_ext fun p hp ↦ ?_).trans
      (h.fac t ⟨.left⟩).symm) ((hc _ _).trans (h.fac t ⟨.right⟩).symm)
    rw [show (BinaryCofan.mk f (j m ((hS m).2 (.inr rfl)))).inl = f from rfl, reassoc_of% hf p hp,
      hc]
    exact (hb p hp).symm

end Sum

/-! ### The extension to the lattice of lower sets -/

section Lattice

variable {P : Type u} [PartialOrder P] [Finite P] {N : P → C.HomotopyCategory}

/-- The inclusion of `P` in the lattice of its upper sets, which are ordered by reverse
inclusion. -/
private def principal (P : Type u) [PartialOrder P] : P →o UpperSet P :=
  ⟨UpperSet.Ici, (UpperSet.Ici_strictMono P).monotone⟩

omit [Finite P] in
private theorem ici_le_ici {p q : P} : UpperSet.Ici p ≤ UpperSet.Ici q ↔ p ≤ q :=
  Set.Ici_subset_Ici

omit [Finite P] in
private theorem isFullInclusion_principal :
    IsFullInclusion (principal P).monotone.functor.op
      (posetObjProp fun U : UpperSet P ↦ ∃ p, UpperSet.Ici p = U) where
  full := ⟨fun f ↦ ⟨(homOfLE (ici_le_ici.1 (leOfHom f.unop))).op,
    Subsingleton.elim _ _⟩⟩
  faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  injective _ _ h := unop_injective (UpperSet.Ici_injective (op_injective h))
  property_iff _ := ⟨fun ⟨p, hp⟩ ↦ ⟨op p, congrArg op hp⟩, fun ⟨p, hp⟩ ↦ ⟨p.unop, congrArg unop hp⟩⟩

private theorem exists_extension (hC : IsStable C) (F : nerve Pᵒᵖ ⟶ C) :
    ∃ H : nerve (UpperSet P)ᵒᵖ ⟶ C, nerveMap (principal P).monotone.functor.op ≫ H = F ∧
      ∀ U, IsColimitDiagram (posetCocone (fun V ↦ ∃ p, UpperSet.Ici p = V) U ≫ H) := by
  obtain ⟨H, hH, hH'⟩ := isFullInclusion_principal.exists_isPointwiseLeftKan F fun U _ ↦ by
    let T := {p : P // U.unop ≤ UpperSet.Ici p}ᵒᵈ
    let L : T ⥤ CostructuredArrow (principal P).monotone.functor.op U :=
      { obj p := .mk (Y := op (OrderDual.ofDual p).1) (homOfLE (OrderDual.ofDual p).2).op
        map f := CostructuredArrow.homMk (homOfLE (leOfHom f)).op (Subsingleton.elim _ _) }
    have : Finite T := inferInstanceAs (Finite {p : P // U.unop ≤ UpperSet.Ici p})
    have := FinitePosetAttachment.nerveFin (T := T)
    obtain ⟨c, hc⟩ := hC.exists_isInfinityColimit (nerveMap (L ⋙ CostructuredArrow.proj _ _) ≫ F)
    refine ⟨T, _, L, ?_, _, (simplicialUndercategoryVertexEquiv _ c).property,
      (isInfinityColimit_iff_isColimitDiagram _ c).1 hc⟩
    rintro V ⟨p, hp⟩ f
    obtain rfl : V = op (UpperSet.Ici p) := congrArg op hp.symm
    refine ⟨OrderDual.toDual ⟨p, leOfHom f.unop⟩, 𝟙 _, Subsingleton.elim _ _, fun q g _ ↦ ?_⟩
    exact ⟨homOfLE (show (OrderDual.ofDual q).1 ≤ p from
      ici_le_ici.1 (leOfHom g.unop)), Subsingleton.elim _ _,
      fun _ _ ↦ Subsingleton.elim _ _⟩
  exact ⟨H, hH, fun U ↦ (isColimitDiagram_inducedCommaCone_iff_posetCocone _ H U).1 (hH' _)⟩

variable {H : nerve (UpperSet P)ᵒᵖ ⟶ C}
  {i : ∀ p, N p ⟶ (homotopyCategoryFunctor H).obj (op (UpperSet.Ici p))}

/-- The map from `N p` to the value of the extension at an upper set which contains `p`. -/
private noncomputable def summand
    (i : ∀ p, N p ⟶ (homotopyCategoryFunctor H).obj (op (UpperSet.Ici p))) (W : UpperSet P) (p : P)
    (hp : p ∈ W) : N p ⟶ (homotopyCategoryFunctor H).obj (op W) :=
  i p ≫ (homotopyCategoryFunctor H).map (homOfLE (UpperSet.le_Ici.2 hp)).op

omit [Finite P] in
private theorem summand_comp {W W' : UpperSet P} (h : W' ≤ W) (p : P) (hp : p ∈ W) :
    summand i W p hp ≫ (homotopyCategoryFunctor H).map (homOfLE h).op = summand i W' p (h hp) := by
  rw [summand, Category.assoc, ← Functor.map_comp]
  rfl

omit [Finite P] in
private theorem mem_erase {U : UpperSet P} {m : P} (hm : Minimal (· ∈ U) m) (p : P) :
    p ∈ U.erase m ↔ p ∈ U ∧ p ≠ m :=
  and_congr_right fun hp ↦ not_congr ⟨fun h ↦ le_antisymm h (hm.2 hp h), fun h ↦ h.le⟩

omit [Finite P] in
private theorem isColimitDiagram_of_le
    (hH : ∀ U, IsColimitDiagram (posetCocone (fun V ↦ ∃ p, UpperSet.Ici p = V) U ≫ H))
    {U V : UpperSet P} (hV : U ≤ V) :
    IsColimitDiagram (posetCocone (fun V ↦ ∃ p ∈ U, UpperSet.Ici p = V) V ≫ H) :=
  (isColimitDiagram_posetCocone_congr (fun _ hV' ↦
    ⟨fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, hV (hV' (hp ▸ le_rfl)), hp⟩⟩) H).2 (hH V)

omit [Finite P] in
private theorem upperSquare {T X Y W : UpperSet P} (h₁ : X ≤ T) (h₂ : Y ≤ T) (h₃ : W ≤ X)
    (h₄ : W ≤ Y) : CommSq (homOfLE h₁).op (homOfLE h₂).op (homOfLE h₃).op (homOfLE h₄).op :=
  ⟨Subsingleton.elim _ _⟩

omit [Finite P] in
/-- The colimit over `U` is a pushout of the colimits over the upper set of a minimal element `m`
and over the complement of `m`. -/
private theorem isPushoutSquare_erase
    (hH : ∀ U, IsColimitDiagram (posetCocone (fun V ↦ ∃ p, UpperSet.Ici p = V) U ≫ H))
    {U W : UpperSet P} {m : P} (hm : Minimal (· ∈ U) m)
    (hc : IsColimitDiagram (posetCocone (fun V ↦ ∃ p ∈ U, UpperSet.Ici p = V) W ≫ H))
    (h₁ : UpperSet.Ici m ≤ UpperSet.Ioi m) (h₂ : U.erase m ≤ UpperSet.Ioi m)
    (h₃ : W ≤ UpperSet.Ici m) (h₄ : W ≤ U.erase m) :
    IsPushoutSquare (nerveSquare (upperSquare h₁ h₂ h₃ h₄) ≫ H) := by
  refine (isColimitDiagram_posetCocone_iff_isPushoutSquare H
    (Q := fun V ↦ UpperSet.Ici m ≤ V ∨ U.erase m ≤ V) (nerveSquare_app_zero_zero _)
    (nerveSquare_app_one_zero _) (nerveSquare_app_zero_one _) (nerveSquare_app_one_one _)
    h₁ h₂ h₃ h₄ (.inl le_rfl) (.inr le_rfl) (.inl h₁) (fun _ _ h ↦ h) fun V _ h h' p hp ↦ ?_).1
    ((isColimitDiagram_posetCocone_iff_of_middle H ?_ ?_).2 hc)
  · exact lt_of_le_of_ne (h hp) (((mem_erase hm p).1 (h' hp)).2).symm
  · rintro _ - ⟨p, hp, rfl⟩
    by_cases hpm : p = m
    · exact .inl (hpm ▸ le_rfl)
    · exact .inr (UpperSet.le_Ici.2 ((mem_erase hm p).2 ⟨hp, hpm⟩))
  · rintro V - (h | h)
    · exact isColimitDiagram_of_le hH ((UpperSet.le_Ici.2 hm.1).trans h)
    · exact isColimitDiagram_of_le hH (UpperSet.le_erase.trans h)

omit [Finite P] in
/-- The value at a lower set, as a coproduct of the value at a smaller one and one more object. -/
private theorem isSum_of_isPushoutSquare (hC : IsStable C) {U W : UpperSet P} {m : P}
    (hm : Minimal (· ∈ U) m) (h₁ : UpperSet.Ici m ≤ UpperSet.Ioi m)
    (h₂ : U.erase m ≤ UpperSet.Ioi m) (h₃ : W ≤ UpperSet.Ici m) (h₄ : W ≤ U.erase m)
    (hW : W ≤ U) (h : IsPushoutSquare (nerveSquare (upperSquare h₁ h₂ h₃ h₄) ≫ H))
    (hI : IsSum (m ≤ ·) _ (summand i (UpperSet.Ici m)))
    (hI' : IsSum (· ∈ UpperSet.Ioi m) _ (summand i (UpperSet.Ioi m)))
    (hU : IsSum (· ∈ U.erase m) _ (summand i (U.erase m))) :
    IsSum (· ∈ U) _ fun p hp ↦ summand i W p (hW hp) := by
  obtain ⟨r₁, r₂, r₃, r₄⟩ := represents_nerveSquare H (upperSquare h₁ h₂ h₃ h₄)
  obtain ⟨s⟩ := hI'.isColimit_binaryCofan (lt_irrefl m)
    (fun p ↦ le_iff_lt_or_eq.trans (or_congr_right eq_comm)) hI
    (f := (homotopyCategoryFunctor H).map (homOfLE h₁).op) fun p hp ↦ summand_comp h₁ p hp
  obtain ⟨s'⟩ := hC.nonempty_isColimit_binaryCofan h r₁ r₂ r₄ r₃ s
  obtain ⟨s'⟩ := (congrArg (fun t ↦ Nonempty (IsColimit (BinaryCofan.mk
    ((homotopyCategoryFunctor H).map (homOfLE h₄).op) t)))
      (summand_comp (i := i) h₃ m le_rfl)).mp ⟨s'⟩
  refine hU.of_isColimit_binaryCofan (m := m) (fun h ↦ ((mem_erase hm m).1 h).2 rfl) (fun p ↦ ?_)
    (fun p hp ↦ summand_comp h₄ p hp) s'
  rw [mem_erase hm]
  exact ⟨fun hp ↦ (em (p = m)).elim .inr fun h ↦ .inl ⟨hp, h⟩,
    fun h ↦ h.elim (·.1) fun h ↦ h ▸ hm.1⟩

private theorem isSum_of_isColimitDiagram (hC : IsStable C)
    (hH : ∀ U, IsColimitDiagram (posetCocone (fun V ↦ ∃ p, UpperSet.Ici p = V) U ≫ H))
    (U : UpperSet P) : ∀ (_ : ∀ p ∈ U, IsSum (p ≤ ·) _ (summand i (UpperSet.Ici p)))
      (W : UpperSet P) (hW : W ≤ U),
      IsColimitDiagram (posetCocone (fun V ↦ ∃ p ∈ U, UpperSet.Ici p = V) W ≫ H) →
        IsSum (· ∈ U) _ fun p hp ↦ summand i W p (hW hp) := by
  have : Finite (UpperSet P) := .of_injective _ SetLike.coe_injective
  induction U using WellFoundedGT.induction with
  | ind U ih =>
  intro hU W hW hc
  obtain hU' | hU' := (U : Set P).eq_empty_or_nonempty
  · have hU₀ (p : P) : p ∉ U := fun hp ↦ (hU' ▸ hp : p ∈ (∅ : Set P))
    have : IsEmpty (posetSubAbove (fun V ↦ ∃ p ∈ U, UpperSet.Ici p = V) W) :=
      ⟨fun ⟨_, _, p, hp, _⟩ ↦ hU₀ p hp⟩
    obtain ⟨a⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2
      ((isColimitDiagram_posetCocone_iff_isInitial H).1 hc)).isInitial_homotopyCategory
    exact fun V _ ↦ ⟨a.to V, fun p hp ↦ (hU₀ p hp).elim, fun _ _ ↦ a.hom_ext _ _⟩
  obtain ⟨m, hm⟩ := (U : Set P).toFinite.exists_minimal hU'
  have hsub {V : UpperSet P} (hV : U < V) : IsSum (· ∈ V) _ (summand i V) :=
    ih V hV (fun p hp ↦ hU p (hV.le hp)) V le_rfl (isColimitDiagram_of_le hH le_rfl)
  have h₁ : UpperSet.Ici m ≤ UpperSet.Ioi m := fun p hp ↦ le_of_lt hp
  have h₂ : U.erase m ≤ UpperSet.Ioi m := fun p hp ↦
    (mem_erase hm p).2 ⟨U.upper (le_of_lt hp) hm.1, ne_of_gt hp⟩
  have h₃ : W ≤ UpperSet.Ici m := UpperSet.le_Ici.2 (hW hm.1)
  have h₄ : W ≤ U.erase m := hW.trans UpperSet.le_erase
  have hlt : U < U.erase m := UpperSet.lt_erase.2 hm.1
  exact isSum_of_isPushoutSquare hC hm h₁ h₂ h₃ h₄ hW (isPushoutSquare_erase hH hm hc h₁ h₂ h₃ h₄)
    (hU m hm.1) (hsub (hlt.trans_le h₂)) (hsub hlt)

end Lattice

variable {P : Type u} [PartialOrder P] [Finite P] {N : P → C.HomotopyCategory}

/-- Let `F` be a functor from the opposite of a finite partially ordered set `P` to a stable
quasicategory, and let `u` be an element of `P`. Suppose that for every `v > u` the value `F v` is
the coproduct of the objects `N q` for `q ≥ v`. If `F u` is the colimit of the values `F v` for
`v > u`, then `F u` is the coproduct of the objects `N q` for `q > u`. -/
theorem _root_.HigherAlgebra.Stable.IsStable.nonempty_isColimit_cofan_of_forall_lt
    (hC : IsStable C) (F : nerve Pᵒᵖ ⟶ C)
    (i : ∀ p, N p ⟶ (homotopyCategoryFunctor F).obj (op p)) (u : P)
    (h : ∀ v, u < v → Nonempty (IsColimit (Cofan.mk (f := fun q : {q // v ≤ q} ↦ N q) _ fun q ↦
      i q.1 ≫ (homotopyCategoryFunctor F).map (homOfLE q.2).op)))
    (hu : IsColimitDiagram (posetCocone (u < ·) u ≫ F)) :
    Nonempty (IsColimit (Cofan.mk (f := fun q : {q // u < q} ↦ N q) _ fun q ↦
      i q.1 ≫ (homotopyCategoryFunctor F).map (homOfLE q.2.le).op)) := by
  obtain ⟨H, rfl, hH⟩ := exists_extension hC F
  let e := homotopyCategoryFunctorNerveMapIso (principal P).monotone.functor.op H
  let i' (p : P) : N p ⟶ (homotopyCategoryFunctor H).obj (op (UpperSet.Ici p)) :=
    i p ≫ e.hom.app (op p)
  have he {v q : P} (hq : v ≤ q) : (i q ≫ (homotopyCategoryFunctor _).map (homOfLE hq).op) ≫
      e.hom.app (op v) = summand i' (UpperSet.Ici v) q hq := by
    rw [Category.assoc, e.hom.naturality]
    exact (Category.assoc _ _ _).symm
  have key {v : P} {S : P → Prop} (hS : ∀ q, S q → v ≤ q) :
      IsSum S _ (fun q hq ↦ i q ≫ (homotopyCategoryFunctor _).map (homOfLE (hS q hq)).op) ↔
        IsSum S _ fun q hq ↦ summand i' (UpperSet.Ici v) q (hS q hq) :=
    isSum_iff_of_iso (e.app (op v)) fun q hq ↦ he (hS q hq)
  refine isSum_iff.1 ((key fun _ ↦ le_of_lt).2 (isSum_of_isColimitDiagram hC hH (UpperSet.Ioi u)
    (fun p hp ↦ (key fun _ ↦ id).1 (isSum_iff.2 (h p hp))) _ (fun _ ↦ le_of_lt) ?_))
  refine (isColimitDiagram_posetCocone_comp_iff_of_embedding (principal P)
    ici_le_ici.1 H (fun a _ ↦ ?_) ?_).1 hu
  · exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨p, hp, hpa⟩ ↦ UpperSet.Ici_injective hpa ▸ hp⟩
  · rintro _ - ⟨p, -, rfl⟩
    exact ⟨p, rfl⟩

end HigherAlgebra.Limits
