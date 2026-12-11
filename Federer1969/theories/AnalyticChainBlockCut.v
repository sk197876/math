(** Federer (1969), 4.2.28, p. 433. The actual measurable
    restriction of a positive-degree oriented analytic block
    to an analytic positive locus is a finite sum of blocks. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric NormDifferentialUP
  HilbertFormCompactness NormBoundedLinearTopology NormClassZeroPositiveLocus
  NormRegularity NormAnalyticUP NormAnalyticLocal NormAnalyticOperations
  ExteriorGrading AlternatingPairing PairingLinear InnerOwnNormTopology
  FunctionalAnalyticSubmanifoldUP FunctionalAnalyticManifold
  AnalyticSubmanifoldUP EuclideanSubmanifoldUP EuclideanSubmanifoldComponents
  SubmanifoldBorel CurrentDomain CurrentSpaces CurrentCoefficientNorms
  CurrentEvaluation CurrentPointEvaluation CurrentIntegrationCriterion
  CurrentMeasurableRestriction CurrentRectifiableSourceUP
  CurrentAlmostUnitRepresentationVariation NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP IntegralCurrentClassesUP
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP
  TopologicalBorel
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness OpenSubspaceMeasure
  SummableRealFunctionUP
  EllipticFiniteTestIntegrals SubmanifoldOrientationUP
  SubmanifoldOrientationBasic
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationActionScale
  SubmanifoldOrientationCurrentRepresentation SubmanifoldOrientationExtension
  SubmanifoldOrientationAmbientAction AnalyticChainUP
  AnalyticChainOrientationField
  AnalyticChainBlockOrientation AnalyticChainBlockCurrentGeometry
  AnalyticChainBlockCurrent AnalyticChainBlockCutGeometry
  AnalyticChainBlockCutAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainBlockCut.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space hB).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation analytic U := (@norm_analytic R X R^o NX NS hNX hNS U).
Local Notation Equations := ('I_(n - m) -> X -> R).
Local Notation Diffs := (X -> 'I_(n - m) -> Hom X R^o).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Variables U S : set X.
Variable a : X.
Variables (f : Equations) (g h : X -> R).
Hypothesis hP : @is_functional_analytic_presentation R n m U S f g.
Hypothesis ha : S a.
Hypothesis hUW : U `<=` W.
Hypothesis hAnalytic : analytic W h.
Local Notation part := (@connected_component XT).
Local Notation B := (part S a).
Local Notation C := (@closure XT B).
Hypothesis hC : @compact XT C.
Hypothesis hCU : C `<=` U.
Variable D : Diffs.
Hypothesis hD : forall x, U x -> forall i,
  has_norm_differential NX NS U (f i) x (D x i).
Variable c : R.
Hypothesis hc : c = 1 \/ c = -1.
Local Notation zeta A := (@analytic_block_field R h2 n m hP.1 D A).
Local Notation oriented A := (fun b => c *: zeta A b).
Local Notation CT := (@current_space R h2 n W hW m).
Local Notation UT := (current_domain R n W).
Local Notation Rect := (@is_rectifiable_current R h2 n W hW m).
Local Notation Ana := (@is_analytic_chain R h2 n W hW m).
Local Notation action := (@current_value R h2 n W hW m).
Local Notation eval := (@current_test_value R h2 n W hW m).
Local Notation orientedAction A z :=
  (@is_submanifold_orientation_current R h2 n m W hW A z).
Local Notation Representable :=
  (@is_integration_representable_current R h2 n m W hW).
Variable T : CT.
Hypothesis hT : orientedAction B (oriented B) T.
Local Notation S' := ([set x | S x /\ h x <> 0]).
Local Notation A := ([set x | W x /\ 0 < h x]).
Local Notation AUp := (@set_val X W @^-1` A).
Local Notation H := (@hausdorff_measure R XT m).
Local Notation HI := (@hausdorff_measure R IT m).
Local Notation gamma := (@open_subspace_measure R XT W (measure_restrict H B)).

(** Source for [analytic_block_positive_cut_current]: the cut
    of the original oriented block in Federer 4.2.28, p. 433
    is the finite sum of its actual oriented analytic block
    pieces. The action and measure are those of 4.1.7 and 4.1.31. *)
Theorem analytic_block_positive_cut_current (hRepT : Representable T) :
  exists hA : measure_measurable
      (@NormalisedCurrent.measure R h2 n m W hW T hRepT) AUp,
  exists (I : finType) (b : I -> X) (P : I -> CT),
    (forall i, let B' := part S' (b i) in
      S' (b i) /\ @compact XT (@closure XT B') /\ @closure XT B' `<=` U /\
        orientedAction B' (oriented B') (P i) /\ Rect (P i) /\ Ana (P i)) /\
    @current_measurable_restriction R h2 n m W hW T hRepT AUp hA = \sum_i P i.
Proof.
have hOpenU x : U x -> norm_domain_interior NX U x :=
  @analytic_block_open_interior R n m U S f g hP x.
have hCutAnalytic := @norm_analytic_open_restriction R X R^o NX NS hNX hNS
  W U h hUW hOpenU hAnalytic.
have [hP' [I [b [hCentre hPieces hDisjoint ePieces]]]] :=
  @analytic_block_positive_cut_components R n m U S a f g h hP ha
    hCutAnalytic hC hCU.
pose B' i := part S' (b i).
pose BW := [set x | B x /\ 0 < h x].
have hBS := (@functional_analytic_presentation_exists R n m U S).2
  (ex_intro _ f (ex_intro _ g hP)).
have hBS' := (@functional_analytic_presentation_exists R n m U S').2
  (ex_intro _ f (ex_intro _ (fun x => g x * h x) hP')).
have hManB : @is_euclidean_submanifold R n m 1%N B.
  apply: (@euclidean_submanifold_component R n m 1%N S a).
  exact: analytic_submanifold_class_one
    (functional_analytic_submanifold_analytic hBS).
have hManB' i : @is_euclidean_submanifold R n m 1%N (B' i).
  apply: (@euclidean_submanifold_component R n m 1%N S' (b i)).
  exact: analytic_submanifold_class_one
    (functional_analytic_submanifold_analytic hBS').
have hBW' : B `<=` W by move=> x hx; apply: hUW; apply: hCU;
  exact: subset_closure.
have hCentre' i : S' (b i).
  have [hb hPos] := hCentre i; split.
  - exact: (@connected_component_sub XT S a (b i) hb).
  by move=> e; rewrite e ltxx in hPos.
have hB'B i : B' i `<=` B by move=> x hx; exact: (hPieces i x hx).1.
have hClosure i : @closure XT (B' i) `<=` C := closureS (hB'B i).
have hClosureU i : @closure XT (B' i) `<=` U := subset_trans (hClosure i) hCU.
have hCompact i : @compact XT (@closure XT (B' i)).
  have e := setIidr (hClosure i).
  have hClosed : @closed XT (@closure XT (B' i)) := @closed_closure XT (B' i).
  rewrite -e.
  exact: compact_closedI hC hClosed.
have hExist i : exists Q : CT, orientedAction (B' i) (zeta (B' i)) Q /\
    Rect Q /\ Rect (-Q) /\ Ana Q /\ Ana (-Q).
  have [Q [hAct [hRect [hRectN [hAna [hAnaN _]]]]]] :=
    @analytic_block_compact_orientation_current R h2 n j W hW U S'
      (b i) f (fun x => g x * h x) hP' (hCentre' i) hUW
      (hCompact i) (hClosureU i) hP.1 D hD.
  by exists Q; split=> //; split=> //; split=> //; split.
have [Q hQ] := choice hExist.
pose P i := c *: Q i.
have hAct' i : orientedAction (B' i) (oriented (B' i)) (P i).
  exact: (@submanifold_orientation_current_action_scale R h2 n m W hW
    (B' i) (zeta (B' i)) (Q i) c (hQ i).1).
have hRectAna i : Rect (P i) /\ Ana (P i).
  rewrite /P; case: hc => ->.
  - by rewrite scale1r; split; [exact: (hQ i).2.1 | exact: (hQ i).2.2.2.1].
  by rewrite scaleN1r; split; [exact: (hQ i).2.2.1 | exact: (hQ i).2.2.2.2].
have hEta0 : @is_submanifold_orienting_field R h2 n m B (zeta B).
  exact: (@analytic_block_component_orienting R n m h2 U S a f g hP
    hP.1 D (ltn0Sn j) hD).
have hEta : @is_submanifold_orienting_field R h2 n m B (oriented B).
  case: hc => ->.
  - have e : (fun b => 1 *: zeta B b) = zeta B
      by apply: funext=> x; rewrite scale1r.
    by rewrite e.
  have e : (fun b => (-1) *: zeta B b) = (fun b => - zeta B b)
    by apply: funext=> x; rewrite scaleN1r.
  rewrite e; exact: submanifold_orienting_field_opposite (ltn0Sn j) hEta0.
have hmH := @hausdorff_measure_is_measure R XT m.
have hBR := @hausdorff_measure_borel_regular R XT m.
have hMass := @analytic_block_compact_hausdorff_finite R n m U S a f g
  hP ha hC hCU.
have hFinite (K : set XT) : @compact XT K -> K `<=` W ->
    (H (B `&` K) < +oo)%E.
  move=> _ _; apply: le_lt_trans _ hMass.
  exact: (@measure_mono R XT H hmH (B `&` K) B (fun x hx => hx.1)).
have [eta [hOn [hOff [_ [_ hRep]]]]] :=
  @submanifold_orientation_current_representation R h2 n m W hW B
    (oriented B) hBW' hManB hFinite hEta T hT.
have hGamma := distribution_representation_measure hRep.
have hOnB : measure_almost_everywhere gamma [set x : UT | B (set_val x)].
  rewrite /measure_almost_everywhere /open_subspace_measure /measure_restrict.
  have e : B `&` (@set_val X W @` (~` [set x : UT | B (set_val x)])) = set0.
    apply/seteqP; split; last by move=> x [].
    by move=> x [hx [y hy he]]; apply: hy; rewrite /= he.
  by rewrite e (measure_empty hmH).
have [eta0 [hEOn [_ [_ hEUnit]]]] :=
  @submanifold_orientation_measurable_extension R h2 n m B
    (oriented B) hManB hEta.
have hUnit : measure_almost_everywhere gamma [set x : UT |
    @current_vector_mass R h2 n m (eta (set_val x)) = 1].
  apply: (@measure_almost_everywhere_mono R UT gamma hGamma _ _ _ hOnB).
  move=> x hx.
  pose q : set_type (B : set XT) := exist _ (set_val x) (mem_set hx).
  change (@current_vector_mass R h2 n m (eta (set_val q)) = 1).
  by rewrite (hOn q) -(hEOn q); exact: hEUnit q.
have hAOpen : @open XT A.
  rewrite openE=> x [hx hPos].
  apply: (@norm_domain_interior_neighbourhood R X NX hNX _ x).1.
  exact: (@norm_class_zero_positive_locus_interior R X NX hNX W h
    (norm_class_continuous (norm_analytic_class_all_orders hAnalytic 0%N))
    x hx hPos).
have hAamb := borel_regular_borel_measurable hmH hBR (open_borel_set hAOpen).
have hBamb := borel_regular_borel_measurable hmH hBR
  ((inner_own_norm_borel_iff hB B).1 (euclidean_submanifold_borel hManB)).
have hA : measure_measurable (@NormalisedCurrent.measure R h2 n m W hW
    T hRepT) AUp.
  rewrite (@current_almost_unit_representation_variation R h2 n m W hW
    T gamma (fun x => eta (set_val x)) hRep hUnit hRepT).
  exact: (@open_subspace_preimage_measurable R XT W (measure_restrict H B) A
    (@measure_restrict_measurable R XT H B A hAamb)).
exists hA, I, b, P; split.
  move=> i; split; first exact: hCentre' i.
  split; first exact: hCompact i.
  split; first exact: hClosureU i.
  split; first exact: hAct' i.
  exact: hRectAna i.
pose xi i x := if pselect (B' i x) then eta x else 0.
have hXiOn i (t : set_type (B' i : set XT)) :
    xi i (set_val t) = oriented (B' i) t.
  rewrite /xi; case: pselect=> hBt; last by case: hBt; exact: set_valP.
  pose q : set_type (B : set XT) := exist _ (set_val t)
    (mem_set (hB'B i _ hBt)).
  change (eta (set_val q) = oriented (B' i) t).
  by rewrite (hOn q).
have hXiOff i x : ~ B' i x -> xi i x = 0 by rewrite /xi; case: pselect.
have hSource i := @submanifold_orientation_current_ambient_action R h2 n m
  W hW (B' i) (oriented (B' i)) (xi i) (P i) (hManB' i)
  (hXiOn i) (hXiOff i) (hAct' i).
apply: (@current_values_extensional R h2 n m W hW) => phi.
rewrite current_value_finite_sum.
pose F x := pairing (eta x) (eval phi x).
pose G x := if pselect (BW x) then F x else 0.
pose Fi i x := pairing (xi i x) (eval phi x).
have eSum : (fun x => \sum_i Fi i x) = G.
  apply: funext=> x; rewrite /G; case: pselect=> hX.
  - have hX' : (\bigcup_(i : I) B' i) x by rewrite -ePieces.
    have [i _ hi] := hX'.
    rewrite (bigD1 i) //=.
    have hOther k : k != i -> Fi k x = 0.
      move=> hk; have hNk : ~ B' k x.
        move=> hkB; exact: (negP hk) (introT eqP (hDisjoint k i x hkB hi)).
      by rewrite /Fi (hXiOff k x hNk) -pairing_leftE linear0.
    have e : \sum_(k | k != i) Fi k x = 0 by apply: big1=> k; exact: hOther k.
    rewrite e addr0 /Fi /xi; by case: pselect.
  apply: big1=> i _.
  have hNi : ~ B' i x by move=> hi; apply: hX; exact: hPieces i x hi.
  by rewrite /Fi (hXiOff i x hNi) -pairing_leftE linear0.
have hInt := @elliptic_finite_test_integrals_sum R IT HI
  (@hausdorff_measure_is_measure R IT m) I Fi (fun i => action (P i) phi)
  (fun i => hSource i phi).
have eH : H = HI by apply: funext=> Q'; exact: inner_own_norm_hausdorff.
rewrite eSum -eH in hInt.
have hGOn x : A x -> G x = F x.
  move=> [hxW hxH]; rewrite /G; case: pselect=> // hNot.
  have hN : ~ B x by move=> hxB; apply: hNot; split.
  by rewrite /F (hOff x hN) -pairing_leftE linear0.
have hGA x : ~ A x -> G x = 0.
  move=> hNot.
  have hN : ~ BW x by move=> [hb hx]; apply: hNot; split=> //;
    exact: hBW' x hb.
  by rewrite /G; case: pselect hN.
have hGB x : ~ B x -> G x = 0.
  move=> hNot.
  have hN : ~ BW x by move=> [hb _]; exact: hNot hb.
  by rewrite /G; case: pselect hN.
have hSub := @analytic_block_trace_restriction_subset_integral R n W H hmH
  B hBamb hBW' A F G _ hGOn hGA hGB hInt.
have hAAct := @analytic_block_unit_representation_restriction_action
  R h2 n m W hW T hRepT gamma (fun x => eta (set_val x)) AUp hA phi
    hRep hUnit.
exact: EFin_inj (measure_integral_unique hAAct hSub).
Qed.
End AnalyticChainBlockCut.
