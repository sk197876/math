(** Federer (1969), 4.2.28, p. 433. The analytic hull at a
    closure point of a block has dimension at most m, gives
    local finite Hausdorff mass, and has a lower-dimensional
    intersection with the cutoff zero germ. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates FiniteDualDimension SetGermUP SetGermSealed
  SetGermOrder SetGermBoundary AnalyticGermRing GermVanishingSealed
  CommutativeIdealUP AnalyticDepthSealed AnalyticVarietyGermUP
  IdealVarietyGermUP IdealVarietyGermSealed IdealVarietyVanishingLaws
  FiniteAnalyticVarietyRelativeClosed AnalyticSourceTranslation
  AnalyticGermFiniteMassRepresentative Federer348RelativeOpenDimension
  FunctionalAnalyticSubmanifoldUP HausdorffMeasure MeasureUP MeasureBasic
  AnalyticChainOrientationField AnalyticChainBlockEquations
  AnalyticChainBlockGermIntersection AnalyticChainBlockTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainBlockGerm.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (Topological.clone (real_norm_metric_space hNX) _).
Local Notation IT := (inner_metric_space hB).
Local Notation G := (@set_germ_space XT 0).
Local Notation A := [the comNzRingType of (@analytic_germ_ring R X NX hNX 0)].
Local Notation e := (@coordinate_basis R n).
Local Notation he := (@coordinate_basisP R n).
Local Notation ideal := (@AnalyticSetIdeal.value R X NX hNX 0).
Local Notation depth := (@AnalyticDepth.value R X ip hB n e he (dual_basis he)).
Local Notation dimG x := (depth (ideal x)).
Local Notation variety := (@is_analytic_variety_germ R X NX hNX 0).
Local Notation hull hI := (@IdealVarietyGerm.value R X NX hNX 0 _ hI).
Local Notation germ := (@set_germ XT 0).
Local Notation meet := (@SetGerms.meet XT 0).
Local Notation shift := (@analytic_block_translate_set R n).
Local Notation HS := (@hausdorff_measure R IT).

(** Source for [analytic_block_analytic_germ_contains_closure]:
    the analytic hull in Federer 4.2.28, p. 433 also contains
    the closure germ, by the relative closedness of its
    representative near the centre. *)
Lemma analytic_block_analytic_germ_contains_closure (B : set X) (v : G) :
  variety v -> set_germ_subset (germ B) v ->
  set_germ_subset (germ (@closure XT B)) v.
Proof.
move=> [U [S [hU0 [hS <-]]]] /set_germ_subset_original [V [hV [hV0 hBS]]].
have [C [hC eS]] := finite_analytic_variety_relative_closed_form hS.
apply/set_germ_subset_original.
exists (U `&` V); split; first exact: openI hS.1 hV.
split; first by split.
move=> x hx [hxU hxV]; rewrite eS; split; first exact hxU.
apply: contrapT=> hxC.
have hOpen : @open XT (V `&` ~` C) := openI hV (closed_openC hC).
have hxOpen : (V `&` ~` C) x by split.
have [y [hyB [hyV hyC]]] := hx _ (open_nbhs_nbhs (conj hOpen hxOpen)).
have hyS := hBS y hyB hyV.
by rewrite eS in hyS; exact: hyC hyS.2.
Qed.

(** Source for [analytic_block_germ_local_finite_mass]: a hull
    of dimension at most m gives the local Hausdorff bound of
    Federer 4.2.28, p. 433 by 3.4.8(13). The neighbourhood
    and the bound are stated at the actual original centre. *)
Lemma analytic_block_germ_local_finite_mass m (B : set X) a (v : G) :
  variety v -> (dimG v <= m)%N -> set_germ_subset (germ (shift a B)) v ->
  exists Q : set X, @open XT Q /\ Q a /\ (HS m (B `&` Q) < +oo)%E.
Proof.
move=> hV hDim hBv.
have [C [_ [eC hMass]]] :=
  @analytic_germ_finite_mass_representative R n v m hV hDim.
have hBC : set_germ_subset (germ (shift a B)) (germ C)
  by rewrite eC.
have [N [hN [hN0 hSub]]] :=
  (@set_germ_subset_original XT 0 (shift a B) C).1 hBC.
pose Q := shift (-a) N.
exists Q; split; first exact: (@analytic_block_translate_open R n (-a) N hN).
split; first by change (N (-a + a)); rewrite addNr.
rewrite -(@analytic_block_translate_hausdorff R n a m (B `&` Q)).
apply: le_lt_trans _ hMass.
apply: (@measure_mono R IT (HS m) (@hausdorff_measure_is_measure R IT m)).
move=> x [hxB hxQ].
have hN' : N x.
  by change (N (-a + (a + x))) in hxQ; rewrite addrA addNr add0r in hxQ.
exact: (@hSub x hxB hN').
Qed.

(** Source for [analytic_block_local_germ_data]: all three
    analytic block estimates of Federer 4.2.28, p. 433 at a
    point of U intersect closure B. The used hull is the actual
    variety of the ideal of the block germ. *)
Theorem analytic_block_local_germ_data m (U S : set X) (b : X)
    (f : 'I_(n - m) -> X -> R) (g : X -> R) (a : X) :
  @is_functional_analytic_presentation R n m U S f g -> S b -> U a ->
  let B := @connected_component XT S b in
  @closure XT B a ->
  let sigma := germ (shift a B) in
  let w := germ (shift a (analytic_block_cutoff_variety U g)) in
  exists hI : @is_finitely_generated_commutative_ideal A (ideal sigma),
    let v := hull hI in
    [ /\ variety v,
      set_germ_subset (germ (shift a (@closure XT B))) v,
      (dimG v <= m)%N,
      meet v w = germ set0 \/ (dimG (meet v w) < m)%N &
      exists Q : set X, @open XT Q /\ Q a /\ (HS m (B `&` Q) < +oo)%E ].
Proof.
move=> hP hb ha B haB sigma w.
pose H := @analytic_block_equation_variety R n m U f.
pose Z := @analytic_block_cutoff_variety R n U g.
have [hH hZ hRel _] := @analytic_block_equation_data R n m U S b f g hP hb.
have ha0 : shift a U 0 by change (U (a+0)); rewrite addr0.
have hHGerm : variety (germ (shift a H)).
  exists (shift a U), (shift a H); split; first exact ha0.
  split; last reflexivity.
  exact: (@finite_analytic_variety_source_translation R X NX hNX U H a hH).
have hWGerm : variety w.
  exists (shift a U), (shift a Z); split; first exact ha0.
  split; last reflexivity.
  exact: (@finite_analytic_variety_source_translation R X NX hNX U Z a hZ).
have hRelA := @analytic_block_translate_relatively_open R n a H B hRel.
have hSU := (@functional_analytic_presentation_exists R n m U S).2
  (ex_intro _ f (ex_intro _ g hP)).
have hBlock : @is_functional_analytic_block R n m U B by exists S; split=> //;
  exists b.
have hNull : HS m.+1 (shift a B) = 0%E.
  rewrite analytic_block_translate_hausdorff.
  exact: (@analytic_block_higher_hausdorff_null R n m U B hBlock).
have [hI hD] := @federer_3_4_8_16 R n (shift a H) (shift a B) m
  hHGerm hRelA hNull.
pose v := hull hI.
have hV : variety v :=
  @ideal_variety_germ_is_variety R X NX hNX 0 _ v
    (@IdealVarietyGerm.laws R X NX hNX 0 _ hI).
have hBV : set_germ_subset sigma v :=
  @set_germ_in_variety_of_its_ideal R X NX hNX 0 sigma hI.
have hBNE : sigma <> germ set0 :=
  @analytic_block_translate_germ_nonempty R n a B haB.
have hDim : (dimG v <= m)%N.
  case: hD => [hEmpty|//].
  exfalso; apply: hBNE; apply: set_germ_subset_empty.
  by rewrite -hEmpty.
have hCl : set_germ_subset (germ (shift a (@closure XT B))) v.
  apply: set_germ_subset_transitive _
    (@analytic_block_analytic_germ_contains_closure (shift a B) v hV hBV).
  apply: set_germ_subset_from_sets.
  exact: (@analytic_block_translate_closure_subset R n a B).
have hDisjoint : meet sigma w = germ set0.
  rewrite /sigma /w (@set_germ_intersection_equation XT 0 _ _ _
    (@SetGerms.laws XT 0)).
  congr (germ _); apply/seteqP; split; last by move=> x [].
  move=> x [hxB [_ hxZ]].
  have hxS := @connected_component_sub XT S b (a + x) hxB.
  exact: ((hP.2.2.2.2.1 (a + x)).1 hxS).2.2 hxZ.
have hCut := @analytic_block_hull_cut_dimension R n sigma w hI
  hWGerm hDisjoint.
exists hI; constructor=> //.
- case: hCut => hCut; first by left.
  right; exact: leq_trans hCut hDim.
- exact: (@analytic_block_germ_local_finite_mass m B a v hV hDim hBV).
Qed.
End AnalyticChainBlockGerm.
