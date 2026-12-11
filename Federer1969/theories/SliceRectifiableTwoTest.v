(** Federer (1969), 4.3.8 (2), p. 444, for one test form psi in
    D^(m-n)(U): from the computation of p. 444 to "<H^m ^ xi, F,
    y>(psi) = [(H^(m-n) restricted f^-1{y}) ^ zeta](psi) for L^n almost
    all y".

    The last two lines of Federer's computation (3.2.22, the coarea
    formula) are taken here as a premise on a function L : R^n -> R
    (L(y) is to be the fibre integral int_(f^-1{y}) <zeta, psi>
    dH^(m-n)): for every bounded Baire function Phi on R^n,
      int Phi(f(x)) <zeta(x), psi(x)> ap J_n f(x) dH^m x
        = int Phi(y) L(y) dL^n y.
    Combined with the first four lines (SliceRectifiableTwoChain.v) for
    Phi = 1 and Phi = 1_B(y,r), the ball argument of
    SliceRectifiableTwoBall.v gives <H^m ^ xi, F, y>(psi) = L(y) for
    L^n almost all y.  Here m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness ExteriorGrading
  AlternatingForms AlternatingPairing RealMetricBackground BaireFunctions
  MetricClosedBalls
  SmoothCompactSet SmoothTestSpaces LipschitzUP NormDifferentialUP
  CurrentSpaces FlatCurrentsUP EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions MapSliceTopAction MapSliceDefinition
  MapSliceCurrent MapSliceBallForm SummableRealFunctionUP
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat SlicePropertiesIntegral
  SliceRectifiableZeta SliceRectifiableTwoChain SliceRectifiableTwoBall.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_rectifiable_two_one_baire]: the constant function
    1 = 1_(R^n) is a bounded real valued Baire function (2.2.15, p. 70),
    used with E = R^n in the proof of Federer 4.3.8 (2), p. 444.
    Supporting lemma. *)
Lemma slice_rectifiable_two_one_baire (R:realType) (n:nat):
  @is_slice_bounded_baire_function R n (fun=>1).
Proof.
split;last by exists 1;split=>// y;rewrite normr1.
by apply:continuous_baire_function=>y;exact:cst_continuous.
Qed.

Section SliceRectifiableTwoTest.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n)).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation ball y r:=(@metric_closed_ball R [the metricType R of YT] y r).
Local Notation chi y r:=(fun z:Y=>if pselect (ball y r z) then 1 else 0:R).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable T:@current_space R h2 N U hU (k+n).
Hypothesis hT:@is_current_rectifiable_source R h2 N (k+n) U hU xi T.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation tX d psi:=(@current_test_value R h2 N U hU d psi).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation hTF:=(@current_rectifiable_simple_density_flat R h2 N (k+n)
  U hU K xi T hXi hT).
Local Notation slice y:=(@map_slice R h2 N n k U hU F hF T hTF y).
Local Notation J:=(slice_rectifiable_jacobian xi F).
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).

(** Source for [slice_rectifiable_two_test_almost]: "<H^m ^ xi, F,
    y>(psi) = [(H^(m-n) restricted f^-1{y}) ^ zeta](psi) for L^n
    almost all y", Federer 4.3.8 (2), p. 444, for one psi in
    D^(m-n)(U), with the coarea part of the computation (its last two
    lines) as the premise on L.  Supporting lemma; "whence we conclude
    (2)" is the ball argument (slice_rectifiable_two_ball_unique). *)
Lemma slice_rectifiable_two_test_almost (psi:DT k) (L:Y->R):
  (forall Phi:Y->R,is_slice_bounded_baire_function Phi->exists b:R,
    is_measure_integral Hm (real_total_integrand (fun x=>
      Phi (F x)*(J x*pairing (zeta x) (tX k psi x)))) b%:E /\
    is_measure_integral Leb (real_total_integrand (fun y=>
      Phi y*L y)) b%:E)->
  measure_almost_everywhere Leb [set y|value k (slice y) psi=L y].
Proof.
move=>hL.
have hS Phi (hPhi:is_slice_bounded_baire_function Phi):=
  slice_rectifiable_two_jacobian_integral hXi hT hF psi hPhi.
have hEq Phi:is_slice_bounded_baire_function Phi->exists a:R,
    is_measure_integral Leb (real_total_integrand (fun y=>
      Phi y*value k (slice y) psi)) a%:E /\
    is_measure_integral Leb (real_total_integrand (fun y=>
      Phi y*L y)) a%:E.
  move=>hPhi;have[a [ha1 ha2]]:=hS Phi hPhi.
  have[b [hb1 hb2]]:=hL Phi hPhi.
  exists a;split=>//.
  by case:(measure_integral_unique ha2 hb1)=>->.
have h1:=hEq _ (slice_rectifiable_two_one_baire R n).
have[a [ha1 ha2]]:=h1.
have hone (u:Y->R):(fun y=>1*u y)=u by apply:funext=>y;rewrite mul1r.
rewrite !hone in ha1 ha2.
apply:(slice_rectifiable_two_ball_unique ha1 ha2)=>y r _.
exact:(hEq _ (slice_rectifiable_two_ball_baire y r)).
Qed.

End SliceRectifiableTwoTest.
