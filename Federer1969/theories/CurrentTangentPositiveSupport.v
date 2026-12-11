(** Federer (1969), 4.3.17(1), p. 457. The actual upper
    positive-density locus lies in the distribution support
    of the represented current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentSpaces CurrentSupportGeometry
  CurrentWholeSupportClosed CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  AdmissibleDeformationRectifiableLocal MetricDensities
  MetricDensityZeroPowerMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [current_tangent_positive_density_in_support]:
    The positive upper-density set in 4.3.17(1), p. 457, is contained in the
    original current support. *)
Theorem current_tangent_positive_density_in_support (R : realType)
    (h2 : (1 + 1 : R) != 0) n m :
  let X := R_n R n in
  let NX := inner_norm (@euclidean_inner_productP R n) in
  let XT := real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R n)) in
  let Full := @setT X in
  let hFull := fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x in
  forall (T : @current_space R h2 n Full hFull m)
    (hT : @is_integration_representable_current R h2 n m Full hFull T),
  [set b : XT | (0 < @upper_metric_density R XT m
    (@CurrentOpenAmbientVariation.value R h2 n m Full hFull T hT) b)%E]
  `<=` @current_support R h2 n Full hFull m T.
Proof.
move=> X NX XT Full hFull T hT x hx.
pose spt := @current_support R h2 n Full hFull m T.
pose mu := @CurrentOpenAmbientVariation.value R h2 n m Full hFull T hT.
have hm := @current_open_ambient_variation_measure R h2 n m Full hFull T hT.
have hNull := @current_open_ambient_variation_carried R h2 n m Full hFull T hT.
have hOpen := closed_openC (@current_whole_support_closed R h2 n m hFull T).
apply: contrapT => hX.
have hD := @null_set_metric_density_zero R XT m mu (~` spt) x hm hNull.
have hZ := (@metric_density_open_restrict_graph R XT m mu (~` spt) x
  0%E hOpen hX).1 hD.
have [hU _] := (metric_density_graph _ _ _ _).1 hZ.
by move: hx; rewrite /= -/mu hU ltxx.
Qed.
