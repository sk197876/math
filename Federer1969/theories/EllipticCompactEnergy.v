(** Federer (1969), 5.2.3, p. 534: the constant coefficient
    test energy and the squared gradient of a compact smooth
    test are summable for the original Lebesgue measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals classical_sets
  constructive_ereal topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanDistributionMeasureContext
  InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness NormMetric RealNormUP
  SymmetricForms SymmetricOperatorNorm ContinuousSymmetricFormAdapter FiniteInnerSymmetricFormBounds
  HomCompositionDeterminant NormClassZeroBilinear NormBoundedBilinearUP
  NormClassOneUP NormRegularity CurrentMapDifferential SmoothCompactSet NormCompactScalarSummability
  EuclideanLebesgueDimensions MeasureIntegralUP SummableRealFunctionUP RealSubsetIntegralGraph
  EllipticSystemForms EllipticTestGradient InnerProductUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactEnergy.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation N := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun t : R^o => (`|t|)%R).
Local Notation mu := (@euclidean_lebesgue_measure R m).

(** Source for [elliptic_constant_form_bilinear_bound]: the
    coefficient form in Federer 5.2.3, p. 534, has a finite
    upper bound in the operator norm of 1.10.5. The Hom space
    has the finite rank-one basis used in 1.4.5. *)
Lemma elliptic_constant_form_bilinear_bound (A : S_m H R^o 2) :
  norm_bounded_bilinear N N NR (elliptic_form_value A).
Proof.
have hBasis := @hom_rank_one_baseP R X Y m k
  (@coordinate_basis R m) (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have [C [hC hA]] := @finite_inner_symmetric_form_bounded R H R^o
  Q hH NR GR.1 _ _ hBasis 2 A.
split; first exact: (elliptic_form_symmetric_bilinear A).1.
exists C; split; first exact: hC.
move=> a b; have h := hA [tuple a; b].
rewrite big_ord_recl big_ord1 in h.
exact: h.
Qed.

(** Source for [elliptic_compact_constant_energy]: both
    sides of the defining strong-ellipticity inequality in
    Federer 5.2.3, p. 534, have finite values on the original
    compact smooth tests. *)
Theorem elliptic_compact_constant_energy (A : S_m H R^o 2) (theta : X -> Y) :
  is_elliptic_system_test setT theta ->
  let D := @current_map_differential R m k setT theta in
  exists a s : R,
    is_elliptic_energy setT (fun _ => A) D D a /\
    is_elliptic_gradient_square setT D s.
Proof.
move=> [hT [K [hK [_ hOff]]]] D.
have hGrad := elliptic_gradient_hilbert_continuous (hT 1%N).
have hDOff := @elliptic_test_gradient_support R m k theta K hK hOff.
change (forall x, ~ K x -> D x = 0) in hDOff.
have hKN := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact (real_norm_metric_space GX) ((fun x : X => x) @` K)) in hKN.
rewrite image_id in hKN.
pose C := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I) hKN.
have hEnergy := @norm_class_zero_bilinear R X H H R^o NX N N NR GH GH GR
  (elliptic_form_value A) (elliptic_constant_form_bilinear_bound A) setT D D hGrad hGrad.
have hSquare : norm_bounded_bilinear N N NR Q.
  split; first exact: inner_bilinear hH.
  exists 1; split; first exact: ler01.
  by move=> x y; rewrite mul1r; exact: inner_cauchy hH x y.
have hSquareCont := @norm_class_zero_bilinear R X H H R^o NX N N NR GH GH GR
  Q hSquare setT D D hGrad hGrad.
pose u x := elliptic_form_value A (D x) (D x).
pose v x := (N (D x)) ^+ 2.
have hVCont : norm_class_zero NX NR setT v.
  have hEq : v = (fun x => Q (D x) (D x)) by apply: funext=> x; rewrite /v inner_norm_sqr.
  by rewrite hEq.
have hUOff x : ~ K x -> u x = 0.
  by move=> hx; rewrite /u (hDOff x hx) (bil0l (elliptic_form_symmetric_bilinear A).1).
have hVOff x : ~ K x -> v x = 0.
  by move=> hx; rewrite /v (hDOff x hx) inner_norm0 expr0n.
pose hm := euclidean_lebesgue_is_measure R m.
have hSum f := @norm_compact_scalar_summable R X NX GX mu hm
  (@euclidean_distribution_measure_borel R m) (@euclidean_distribution_measure_compact_finite R m) C f.
have [a ha] := hSum u hEnergy hUOff.
have [s hs] := hSum v hVCont hVOff.
exists a, s; split.
- exact: (@real_subset_integral_total R T mu setT u u a%:E
    (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I))).2 ha.
- exact: (@real_subset_integral_total R T mu setT v v s%:E
    (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I))).2 hs.
Qed.
End CompactEnergy.
