(** Federer (1969), 4.2.28, p. 433. The two currents of an
    analytic block with compact closure in its defining open
    set are actual rectifiable analytic chains in W. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric NormDifferentialUP
  HilbertFormCompactness SmoothCompactSet InnerOwnNormTopology
  FunctionalAnalyticSubmanifoldUP FunctionalAnalyticManifold
  FunctionalAnalyticContainment AnalyticSubmanifoldUP
  EuclideanSubmanifoldUP EuclideanSubmanifoldComponents
  HausdorffMeasure MeasureUP MeasureBasic CurrentVectorSpaces CurrentSpaces
  CurrentSupportGeometry CurrentBoundary CurrentBoundarySupport
  IntegralCurrentClassesUP IntegralCurrentLocalClasses
  IntegralCurrentUnionGroups SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentSealed
  SubmanifoldOrientationCurrentProperties SubmanifoldOrientationCompactSupport
  SubmanifoldOrientationCompactField SubmanifoldOrientationAmbientAction
  CurrentIntegerSimpleDensityRectifiable AnalyticSetLocalDepth
  AnalyticChainUP AnalyticChainOrientationField AnalyticChainBlockOrientation
  AnalyticChainBlockCurrentGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainBlockCurrent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n j : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space hB).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Equations := ('I_(n - m) -> X -> R).
Local Notation Diffs := (X -> 'I_(n - m) -> Hom X R^o).
Local Notation Presentation := (@is_functional_analytic_presentation R n m).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Variables U S : set X.
Variable b : X.
Variables (f : Equations) (g : X -> R).
Hypothesis hP : Presentation U S f g.
Hypothesis hb : S b.
Hypothesis hUW : U `<=` W.
Local Notation B := (@connected_component XT S b).
Local Notation C := (@closure XT B).
Hypothesis hC : @compact XT C.
Hypothesis hCU : C `<=` U.
Variable hmn : (m <= n)%N.
Variable D : Diffs.
Hypothesis hD : forall x, U x -> forall i,
  has_norm_differential NX NS U (f i) x (D x i).
Local Notation zeta := (@analytic_block_field R h2 n m hmn D B).
Local Notation Curr := (@current_space R h2 n W hW m).
Local Notation Rect := (@is_rectifiable_current R h2 n W hW m).
Local Notation spt k := (@current_support R h2 n W hW k).
Local Notation bd := (@current_boundary R h2 n j W hW).
Local Notation blockAction :=
  (@is_submanifold_orientation_current R h2 n m W hW B zeta).
Local Notation analyticChain := (@is_analytic_chain R h2 n W hW m).
Local Notation HM := (@hausdorff_measure R XT m).

(** Source for [analytic_block_compact_orientation_current]:
    the two currents of Federer 4.2.28, p. 433 associated to
    ± zeta are rectifiable analytic chains in W. The action
    of the displayed positive orientation is precisely the
    Hausdorff integration of 4.1.31(1). *)
Theorem analytic_block_compact_orientation_current :
  exists T : Curr,
    blockAction T /\ Rect T /\ Rect (-T) /\
    analyticChain T /\ analyticChain (-T) /\
    spt m T `<=` C /\ spt j (bd T) `<=` U `&` (C `\` B).
Proof.
have hSU := (@functional_analytic_presentation_exists R n m U S).2
  (ex_intro _ f (ex_intro _ g hP)).
have hSubMan : @is_euclidean_submanifold R n m 1%N B.
  apply: (@euclidean_submanifold_component R n m 1%N S b).
  exact: analytic_submanifold_class_one
    (functional_analytic_submanifold_analytic hSU).
have hField : @is_submanifold_orienting_field R h2 n m B zeta :=
  @analytic_block_component_orienting R n m h2 U S b f g hP hmn D
    (ltn0Sn j) hD.
have hBC : B `<=` C := @subset_closure XT B.
have hCW : C `<=` W := subset_trans hCU hUW.
have hBW : B `<=` W := subset_trans hBC hCW.
have hMass := @analytic_block_compact_hausdorff_finite R n m U S b f g
  hP hb hC hCU.
have hFinite (K : set XT) : @compact XT K -> K `<=` W ->
    (HM (B `&` K) < +oo)%E.
  move=> _ _.
  apply: le_lt_trans _ hMass.
  exact: (@measure_mono R XT HM (@hausdorff_measure_is_measure R XT m)
    (B `&` K) B (fun x hx => hx.1)).
pose T := @SubmanifoldOrientationCurrent.value R h2 n m W hW B zeta
  hBW hSubMan hFinite hField.
have [hAction [_ hBdB]] := @submanifold_orientation_current_properties
  R h2 n j W hW B zeta hBW hSubMan hFinite hField.
pose K := @Build_smooth_compact_set R X NX hNX W C hCW hC.
have hST : spt m T `<=` C :=
  @submanifold_orientation_current_compact_support R h2 n m W hW B zeta
    T hAction K hBC.
have hBdCarrier : spt j (bd T) `<=` U `&` (C `\` B).
  move=> x hx.
  have hxC := hST x (@current_boundary_support_subset R h2 n j W hW T x hx).
  split; first exact: hCU x hxC.
  split; first exact hxC.
  exact: (hBdB x hx).2.
have hMassK : (@hausdorff_measure R IT m (B `&` smooth_compact_carrier K)
    < +oo)%E.
  change (@hausdorff_measure R IT m (B `&` C) < +oo)%E.
  by rewrite (setIidl hBC) -inner_own_norm_hausdorff.
have [xi [hXi [hOn [hOff hInt]]]] :=
  @submanifold_orientation_compact_field R h2 n m W B zeta K
    hSubMan hField hMassK.
have hXiSource := @submanifold_orientation_current_ambient_action R h2 n m
  W hW B zeta xi T hSubMan
  (fun t => hOn t (hBC _ (set_valP t)))
  (fun x hx => hOff x (fun h => hx h.1)) hAction.
have hRect : Rect T :=
  @current_integer_simple_density_rectifiable R h2 n m W hW K xi T
    hXi hXiSource hInt.
have [_ _ hOpp] := @rectifiable_current_union_subgroup R h2 n m W hW.
have hRectOpp : Rect (-T) := hOpp T hRect.
have hAna : analyticChain T.
  constructor.
  - exact: locally_rectifiable_current_is_integral_flat
      (global_rectifiable_current_is_local hRect).
  - move=> a ha.
    have haC := hST a ha.
    have [hDim _] := @analytic_block_local_depths R n m U S b f g a
      hP hb (@hCU a haC) haC.
    exact: leq_trans (@analytic_block_local_depth_mono R n _ _ a hST) hDim.
  - move=> a ha.
    have [haU [haC haNot]] := hBdCarrier a ha.
    have [_ hDim] := @analytic_block_local_depths R n m U S b f g a
      hP hb haU haC.
    apply: leq_trans (@analytic_block_local_depth_mono R n _ _ a hBdCarrier) _.
    by rewrite -ltnS; exact: hDim haNot.
exists T; split=> //; split=> //; split=> //; split=> //.
split; first exact: analytic_chain_negate hAna.
by split.
Qed.
End AnalyticChainBlockCurrent.
