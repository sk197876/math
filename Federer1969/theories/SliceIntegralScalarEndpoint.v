(** Federer (1969), 4.3.6, p. 443: identify the one-sided
    scalar slice of the integral current with the map slice,
    using the two-sided mean of 4.3.4. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanOneNormDifferential EuclideanLebesgueDimensions
  EuclideanLebesgueBijections RealMetricBackground
  SmoothCompactSet CurrentSpaces CurrentDegreeTransport
  CurrentBoundary CurrentSlicesUP IntegralCurrentClassesUP IntegralCurrentInclusions
  NormalCurrentsUP FlatCurrentsUP LipschitzUP LipschitzBasic LipschitzNeighbourhoodRetractUP
  MetricLipschitzComposition MetricLocalLipschitzContinuity CurrentApproximationOpenRestriction
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureBijectionLaws CartesianMeasureAlmost
  UlamCountable LebesgueScalarMeasure
  MapSliceDefinition MapSliceImage SliceScalarBallTrapezoid SliceScalarBallMean
  SliceIntegralScalarBase.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralScalarEndpoint.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R 1))).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Variable K : smooth_compact_set hNX Full.
Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R XT Full
  (smooth_compact_carrier K).
Local Notation C d := (@current_space R h2 N Full hFull d).
Local Notation Tr d e h := (@current_degree_transport R h2 N Full hFull d e h).
Local Notation Int d := (@is_integral_current_supported_in R h2 N Full hFull d K).
Local Notation Flat d := (@is_flat_current R h2 N d Full hFull).
Local Notation p := (@euclidean_one_project R).
Local Notation e := (@euclidean_one_embed R).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (lebesgue_scalar_is_measure R).

(** Source for [slice_integral_ambient_scalar]: the scalar case of
    Federer 4.3.6, p. 443. The one-sided slices agree outside the
    countable exceptional set of 4.2.1, p. 395, and then the
    mean of 4.3.4, pp. 440–441, is integral. *)
Lemma slice_integral_ambient_scalar (f : X -> Y)
    (hf : @is_metric_lipschitz R XT YT Full f) (T : C (k+1))
    (hT : Flat (k+1) T) :
  Int (k+1) T -> measure_almost_everywhere (@euclidean_lebesgue_measure R 1)
    [set y | Int k (@map_slice R h2 N 1 k Full hFull f (metric_lipschitz_is_local hf) T hT y)].
Proof.
move=> hI.
pose h := addn1 k.
pose S := Tr _ _ h T.
have hSI : Int k.+1 S.
  have hCast d j (he : d=j) (Q : C d) : Int d Q -> Int j (Tr d j he Q).
    by case: j / he.
  exact: hCast _ _ _ _ hI.
have hST : Tr _ _ (esym h) S = T.
  have hCancel d j (he : d=j) (Q : C d) : Tr _ _ (esym he) (Tr _ _ he Q) = Q.
    by case: j / he.
  exact: hCancel.
pose hSN := integral_current_normal_supported hSI.
pose u x := p (f x).
have hp : @is_metric_lipschitz R YT (real_line_metric R) setT p.
  apply: (@metric_lipschitz_of_bound R YT (real_line_metric R) setT p 1).
  split; first exact: ler01.
  move=> x y _ _.
  rewrite mul1r real_line_metric_distanceE real_norm_metric_distanceE euclidean_one_norm_coordinate.
  by rewrite /euclidean_one_project !ffunE.
have hU : @is_metric_lipschitz R XT (real_line_metric R) Full u :=
  metric_lipschitz_whole_composite hf hp.
pose hu := @slice_scalar_composed_project_continuous R N f hf.
have hPlus := @slice_integral_scalar_plus_almost R h2 N K hRet u hU k S hSI.
pose Plus r := @current_slice_plus R h2 N k Full hFull u hu S hSN.1.1.1 hSN.1.1.2 r.
pose Minus r := @current_slice_minus R h2 N k Full hFull u hu S hSN.1.1.1 hSN.1.1.2 r.
have hPlus' : measure_almost_everywhere L1 [set r | Int k (Plus r)].
  have huE : metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hU) = hu :=
    Prop_irrelevance _ _.
  change (measure_almost_everywhere L1
    [set r | Int k (@current_slice_plus R h2 N k Full hFull u hu S hSN.1.1.1 hSN.1.1.2 r)]).
  rewrite -huE.
  exact hPlus.
have [E [hE hEq]] := @current_slice_countable_exceptional_equality R h2 N k Full hFull
  u hu S hSN.1.1.1 hSN.1.1.2.
have hE0 : L1 E = 0%E.
  apply: (@measure_countable_null_singletons R (real_line_metric R) L1 hL1 E hE).
  by move=> r _; exact: lebesgue_scalar_singleton.
have hGood : measure_almost_everywhere L1 (~` E).
  by rewrite /measure_almost_everywhere setCK.
have hA : measure_almost_everywhere L1 [set r |
    Int k (@map_slice R h2 N 1 k Full hFull f (metric_lipschitz_is_local hf) T hT (e r))].
  apply: (measure_almost_everywhere_mono hL1 _
    (measure_almost_everywhere_and hL1 hPlus' hGood))=> r [hr hEr].
  have hMean := @federer_4_3_4_flat_mean R h2 N k Full hFull S hSN.1 K hSN.2 f hf r.
  rewrite /Plus /Minus in hEq.
  rewrite - (hEq r hEr) -mulr2n -scaler_nat scalerA mulVf ?scale1r in hMean.
  - move: hMean.
    generalize (@slice_scalar_original_flat R h2 N k Full hFull S hSN.1 K hSN.2).
    rewrite hST => hS.
    have hF : @metric_local_lipschitz_domain_restriction R XT YT setT Full
        f (fun _ _ => Logic.I) (metric_lipschitz_is_local hf) = metric_lipschitz_is_local hf :=
      Prop_irrelevance _ _.
    rewrite hF (Prop_irrelevance hS hT) => hMean.
    change (Int k (@map_slice R h2 N 1 k Full hFull f (metric_lipschitz_is_local hf) T hT (e r))).
    rewrite hMean.
    exact: hr.
  - exact: h2.
exact: (measure_bijection_almost_everywhere_iff
  (measure_bijection_inverse (positive_euclidean_line_bijection R)) _).1 hA.
Qed.
End SliceIntegralScalarEndpoint.
