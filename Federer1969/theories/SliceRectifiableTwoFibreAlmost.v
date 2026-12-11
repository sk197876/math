(** Federer (1969), 4.3.8 (2), p. 444, for one test form psi in
    D^(m-n)(U): from the computation to
      <H^m ^ xi, F, y>(psi) = int <zeta_y(x), psi(x)> dH^(m-n) x
    for L^n almost all y, where zeta_y is the fibre field
    (SliceRectifiableTwoFibre.v), i.e. "<H^m ^ xi, F, y>(psi) =
    [(H^(m-n) restricted f^-1{y}) ^ zeta](psi)".

    Proof details supplied.  By the coarea formula with Phi = 1
    (SliceRectifiableTwoFibreCoarea.v) the inner integrals form an
    L^n summable function on Z, so for L^n almost all y in Z the
    H^(m-n) integral of <zeta_y, psi> exists and is real (2.4.4); for
    y outside Z, f^-1{y} is empty.  Hence the inner integral for a
    bounded Baire Phi equals Phi(y) L_psi(y) for L^n almost all y,
    which is the premise of SliceRectifiableTwoTest.v.  Here
    m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  MeasureSummableFiniteValues ExteriorGrading AlternatingForms
  AlternatingPairing RealMetricBackground BaireFunctions MetricClosedBalls
  SmoothCompactSet SmoothTestSpaces LipschitzUP NormDifferentialUP
  CurrentSpaces FlatCurrentsUP EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions MapSliceDefinition SummableRealFunctionUP
  SummableRealArithmetic PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension ParameterizedIntegral CurrentRectifiableFieldUP
  CurrentRectifiableFieldLocus CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat SlicePropertiesIntegral
  SliceRectifiableZeta SliceRectifiableTwoChain SliceRectifiableTwoTest
  SliceRectifiableTwoFibre SliceRectifiableTwoFibreCoarea.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoFibreAlmost.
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
Local Notation XI:=(inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Hk:=(@hausdorff_measure R XI k).
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation ff:=(slice_rectifiable_fibre_field h2 xi F).
Local Notation L:=(slice_rectifiable_fibre_integral xi F).
Local Notation J:=(slice_rectifiable_jacobian xi F).
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).

(** Source for [slice_rectifiable_two_fibre_almost]: for L^n almost all
    y the integral int_(f^-1{y}) <zeta(x), psi(x)> dH^(m-n) x exists
    and is real, Federer 4.3.8 (2), p. 444, last line of the
    computation (3.2.22 (3), p. 258, with 2.4.4).  Supporting lemma
    (proof detail in the header). *)
Lemma slice_rectifiable_two_fibre_almost (psi:DT k):
  measure_almost_everywhere Leb [set y|is_measure_integral Hk
    (real_total_integrand (fun x=>pairing (ff y x) (tX k psi x)))
    (L psi y)%:E].
Proof.
have hL:=@euclidean_lebesgue_is_measure R n.
have h1:=slice_rectifiable_two_one_baire R n.
have[Z [hWZ hA]]:=slice_rectifiable_two_fibre_coarea hXi hT hF psi.
have[a [hS hP]]:=hA _ h1.
have[b [_ hb]]:=slice_rectifiable_two_jacobian_integral hXi hT hF psi h1.
rewrite (measure_integral_unique hS hb) in hP.
have hFin:=measure_summable_finite_almost hL (ex_intro _ b hP).
apply:(measure_almost_everywhere_mono hL _ hFin)=>y [t [ht hfin]].
move/partial_function_zero_extension_graph:ht=>[[hZy ht]|[hZy _]];
  last first.
  have h0:=slice_rectifiable_two_fibre_null psi (fun h=>hZy (hWZ _ h)).
  by rewrite /= (slice_rectifiable_fibre_integral_spec h0).
move/(parameterized_integral_specification _ _ y t):ht.
rewrite -(fineK hfin)=>ht.
change (is_measure_integral Hk (real_total_integrand (fun x=>
  1*pairing (ff y x) (tX k psi x))) (fine t)%:E) in ht.
have hone:(fun x=>1*pairing (ff y x) (tX k psi x))=
  (fun x=>pairing (ff y x) (tX k psi x)) by apply:funext=>x;rewrite mul1r.
rewrite hone in ht.
by rewrite /= (slice_rectifiable_fibre_integral_spec ht).
Qed.

(** Source for [slice_rectifiable_two_coarea_premise]: "int_E
    int_(f^-1{y}) <zeta(x), psi(x)> dH^(m-n) x dL^n y" equals the
    fourth line of the computation, Federer 4.3.8 (2), p. 444, for a
    bounded Baire Phi in place of 1_E, with the inner integral
    L_psi(y): the premise of slice_rectifiable_two_test_almost.
    Supporting lemma (proof detail in the header). *)
Lemma slice_rectifiable_two_coarea_premise (psi:DT k):
  forall Phi:Y->R,is_slice_bounded_baire_function Phi->exists b:R,
    is_measure_integral Hm (real_total_integrand (fun x=>
      Phi (F x)*(J x*pairing (zeta x) (tX k psi x)))) b%:E /\
    is_measure_integral Leb (real_total_integrand (fun y=>
      Phi y*L psi y)) b%:E.
Proof.
move=>Phi hPhi.
have hL:=@euclidean_lebesgue_is_measure R n.
have hk:=@hausdorff_measure_is_measure R XI k.
have[Z [hWZ hA]]:=slice_rectifiable_two_fibre_coarea hXi hT hF psi.
have[a [hS hP]]:=hA Phi hPhi.
have[b [_ hb]]:=slice_rectifiable_two_jacobian_integral hXi hT hF psi hPhi.
rewrite (measure_integral_unique hS hb) in hP.
exists b;split=>//;apply:(measure_integral_almost_equal hL hP).
apply:(measure_almost_everywhere_mono hL _
  (slice_rectifiable_two_fibre_almost psi))=>y hy.
exists (Phi y*L psi y)%:E;split;last exact/real_total_integrand_graph.
apply/partial_function_zero_extension_graph.
case:(pselect (Z y))=>hZy;[left|right];split=>//.
  apply/(parameterized_integral_specification _ _ y _).
  exact:(@real_total_integral_scale R _ Hk hk _ _ (Phi y) hy).
have h0:=slice_rectifiable_two_fibre_null psi (fun h=>hZy (hWZ _ h)).
by rewrite (slice_rectifiable_fibre_integral_spec h0) mulr0.
Qed.

(** Source for [slice_rectifiable_two_test_fibre]: "<H^m ^ xi, F,
    y>(psi) = [(H^(m-n) restricted f^-1{y}) ^ zeta](psi) for L^n
    almost all y", Federer 4.3.8 (2), p. 444, for one psi in
    D^(m-n)(U), read with 4.1.7 as an H^(m-n) integral of <zeta_y,
    psi>.  Supporting lemma. *)
Lemma slice_rectifiable_two_test_fibre (psi:DT k):
  measure_almost_everywhere Leb [set y|is_measure_integral Hk
    (real_total_integrand (fun x=>pairing (ff y x) (tX k psi x)))
    (value k (slice y) psi)%:E].
Proof.
have hL:=@euclidean_lebesgue_is_measure R n.
have h1:=slice_rectifiable_two_test_almost hXi hT hF
  (slice_rectifiable_two_coarea_premise psi).
apply:(measure_almost_everywhere_mono hL _ (measure_almost_everywhere_and hL
  h1 (slice_rectifiable_two_fibre_almost psi)))=>y [h1y h2y].
by rewrite /= h1y.
Qed.

End SliceRectifiableTwoFibreAlmost.
