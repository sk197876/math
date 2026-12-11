(** Federer (1969), 4.2.29, p. 434. The original variation
    of a locally rectifiable current is defined everywhere.
    Compact test localization and finite pasting combine
    the genuine local rectifiable representatives. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finmap classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  SmoothCompactSet SmoothTestSpaces AlternatingZero CurrentDomain CurrentSpaces
  CurrentSupportGeometry CurrentSupportAgreement CurrentContraction
  CurrentContractionSupport CurrentTestContractionSupport
  CurrentNeighbourhoodCutoff CurrentScalarPlateau
  CurrentIntegrationCriterion CurrentRepresentableLinear
  CurrentRepresentableSmoothProducts CurrentLocalRepresentation
  CurrentMeasurableRestriction CurrentSlicesUP NormalisedCurrentSealed MeasureUP
  CurrentFiniteMassRepresentation RectifiableCurrentBasic
  IntegralCurrentClassesUP TopologicalBorel TopologicalGroupUP
  SubtypeCompactHausdorff IsotropyGroupTopology
  CompactFiniteCover AnalyticChainFinitePasting.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocallyRectifiableRepresentation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation CT := (@current_space R h2 n W hW m).
Local Notation UT := (current_domain R n W).
Local Notation DT := (@current_test_space R h2 n W hW m).
Local Notation spt := (@current_support R h2 n W hW m).
Local Notation testSpt := (@current_test_support R h2 n m W hW).
Local Notation action := (@current_value R h2 n W hW m).
Local Notation Rep := (@is_integration_representable_current R h2 n m W hW).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 n m W hW T hT).
Variable T : CT.

(** Source for [locally_rectifiable_current_representable]:
    the holomorphic-chain hypothesis in Federer 4.2.29,
    p. 434 permits the original variation and normalized
    orientation of 4.1.7. *)
Theorem locally_rectifiable_current_representable :
  @is_locally_rectifiable_current R h2 n W hW m T -> Rep T.
Proof.
move=> hLocal.
apply: (@current_compact_agreement_representation R h2 n m W hW T) => K.
pose J := [the choiceType of set_type (smooth_compact_carrier K : set XT)].
have hR (x : J) : exists (O : set X) (P : CT),
  @open XT O /\ O (set_val x) /\ O `<=` W /\
  Rep P /\ spt (T-P) `<=` W `\` O.
  have hxW := smooth_compact_in_domain K (set_val x) (set_valP x).
  have [P [[L hP] hNo]] := @hLocal (set_val x) hxW.
  have [O [hO [hxO [hOW hAgree]]]] :=
    @current_agreement_near_point R h2 n m W hW T P (set_val x) hxW hNo.
  exists O, P; split=> //; split=> //; split=> //.
  split.
  - exact: current_finite_mass_representation
  (rectifiable_current_finite_mass hP).
  exact: (@current_support_difference_agreement R h2 n m W hW T P O hO hAgree).
have [O hO] := choice hR.
have [P hP] := choice hO.
have hCover : smooth_compact_carrier K `<=` (\bigcup_(x in setT) O x).
  move=> x hx.
  pose a : J := exist _ x (mem_set hx).
  exists a; first exact Logic.I.
  exact: (hP a).2.1.
have [F _ hF] := @compact_open_finite_cover XT J setT O
  (smooth_compact_carrier K) (smooth_compact_is_compact K)
  (fun x _ => (hP x).1) hCover.
pose I := (F : finType).
pose A (i : I) := O (val i).
pose G : set X := \bigcup_i A i.
have hKsub : smooth_compact_carrier K `<=` G.
  move=> x hx.
  have [a ha hxO] := @hF x hx.
  by exists ((Sub a ha) : I).
have hG : @open XT G by apply: bigcup_open=> i _; exact: (hP (val i)).1.
have hGW : G `<=` W.
  move=> x [i _ hx].
  have hDom := (hP (val i)).2.2.1.
  exact: (@hDom x hx).
have [gamma [hGamma [V [_ [hKV [_ hOne]]]]]] :=
  @current_neighbourhood_scalar_cutoff R h2 n W hW K G hG hKsub hGW.
pose g := smooth_test_inclusion (@current_smooth_space_laws R h2 n W hW 0%N)
  gamma.
pose M := @current_contraction R h2 n 0%N m W hW g.
pose S := M T.
pose P' (i : I) := M (P (val i)).
have hRepSubgroup : is_subgroup (fun S T : CT => S+T) (fun T => -T) 0 Rep.
  constructor.
  - exact: (@represented_current_zero R h2 n m W hW).
  - move=> Q Q' hQ hQ'.
    have h := @represented_current_linear R h2 n m W hW 1 Q Q' hQ hQ'.
    by rewrite scale1r in h.
  move=> Q hQ.
  have h := @represented_current_difference R h2 n m W hW 0 Q
    (@represented_current_zero R h2 n m W hW) hQ.
  by rewrite sub0r in h.
have hMeas (i : I) Q (hQ : Rep Q) :
    measure_measurable (mu Q hQ) (@set_val X W @^-1` A i).
  apply: (@current_slice_borel_set_measurable R h2 n W hW m Q hQ).
  apply: open_borel_set.
  exact: ((@continuousP UT XT set_val).1
    (@set_type_val_continuous XT W) (A i) (hP (val i)).1).
have hCut (i : I) Q (hQ : Rep Q) :
    Rep (@current_measurable_restriction R h2 n m W hW Q hQ
      (@set_val X W @^-1` A i) (@hMeas i Q hQ)).
  exact: current_measurable_restriction_representable.
have hRepS : Rep S.
  apply: (@analytic_chain_finite_pasting R h2 n m W hW S Rep hRepSubgroup
    (fun Q hQ => hQ) I A (fun i => (hP (val i)).1) hMeas hCut P').
  - move=> i.
    exact: (@current_contraction_represented R h2 n 0%N m W hW
      g (P (val i)) (hP (val i)).2.2.2.1).
  - move=> i x hx.
    have hx' : spt (M (T - P (val i))) x by rewrite linearB.
    have h := @current_contraction_support_subset R h2 n 0%N m W hW
      g (T - P (val i)) x hx'.
    have hNear := (hP (val i)).2.2.2.2.
    exact: (@hNear x h).
  exact: subset_trans (@current_contraction_test_support_subset
    R h2 n 0%N m W hW gamma T) hGamma.
exists S; split; first exact hRepS.
move=> psi hPsi.
rewrite /S /M current_contraction_evaluation.
have hPlateau x : smooth_compact_carrier K x ->
    @current_smooth_value R h2 n W hW 0%N g x =
      @zero_form R X R^o 1.
  move=> hx; exact: (hOne x (@hKV x hx)).
by rewrite (@current_scalar_test_plateau R h2 n m W hW K g hPlateau psi hPsi).
Qed.
End LocallyRectifiableRepresentation.
