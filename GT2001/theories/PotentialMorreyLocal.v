(** Gilbarg and Trudinger (2001), Theorem 7.17, pp. 163–164.
    Localise the classical Morrey estimate to a function of
    class one on a neighbourhood of the closed ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric Hom FiniteCoordinates
  EuclideanLebesgueDimensions EuclideanNormClosedBalls MetricClosedBalls
  NormDifferentialUP NormClassOneUP NormRegularity NormCutoffProductClass
  NormDifferentialLocalAgreement NormDifferentialDirectional NormOpenTopology NormBoundedLinearTopology
  SmoothCompactSet SmoothCompactCutoffSealed SmoothCompactCutoffUP
  CompactSupportFunctionUP RealPower EuclideanBallVolume
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction PartialFunctionUP MeasureLpAlmostEquality
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality ConjugateExponents.
From GT2001 Require Import PotentialMorreyBall SobolevClassicalGradient.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MorreyLocal.
Variables (R : realType) (n : nat) (p r : R).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation X := (R_n R n).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Variable c : T.
Local Notation U := [set y : T | NX (y-c) < r].
Local Notation K := [set y : XT | NX (y-c) <= r].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation q := (finite_conjugate_exponent p).
Local Notation eta := (n%:R+(1-n%:R)*q).
Local Notation gamma := (1-n%:R/p).
Local Notation C := ((2:R)^+n/(n%:R*omega)).
Local Notation factor := (real_power ((n%:R*omega)*eta^-1) q^-1).
Variable O : set X.
Variable hO : forall x, O x -> norm_domain_interior NX O x.
Variables (u : X -> R^o) (D : X -> Hom X R^o).
Local Notation f := (fun y : T => NX (@gt_classical_gradient R n D y)).
Local Notation len := (finite_total_scalar_lp_norm mu p%:E).

Theorem gt_7_17_local_class_one_ball_oscillation :
  (0 < n)%N -> n%:R < p -> 0 < r -> K `<=` O ->
  is_norm_class_one_field NX NS O u D ->
  total_scalar_lp mu p%:E f /\
  forall x y, U x -> U y ->
    `|u x-u y| <= (2*C*factor)*real_power r gamma*len f.
Proof.
move=> hn hp hr hKO hD.
have hK : compact K.
  have h := @euclidean_norm_closed_ball_compact R n c r.
  have e : metric_closed_ball (c:XT) r = K.
    apply: funext=> x.
    change ((NX (c-x)<=r) = (NX (x-c)<=r) :> Prop).
    by rewrite -opprB inner_normN.
  by rewrite e in h.
pose KC := @Build_smooth_compact_set R X NX GX O K hKO hK.
pose chi := @SmoothCompactCutoff.value R X NX GX n (@coordinate_basis R n)
  (@coordinate_basisP R n) O KC hO.
have hChi := @SmoothCompactCutoff.laws R X NX GX n (@coordinate_basis R n)
  (@coordinate_basisP R n) O KC hO.
pose F x := chi x *: u x.
have hClass : norm_class GX GS O u 1%N.
  apply: (@norm_class_firstP R X R^o NX NS GX GS O u).2.
  by exists D.
pose W := @real_function_support R XT chi.
have hFull : norm_class GX GS setT F 1%N.
  exact: (@norm_class_cutoff_product R X R^o NX NS GX GS O W chi u 1%N
    hClass (smooth_cutoff_class hChi 1%N) (@real_function_support_closed R XT chi)
    (smooth_cutoff_support_in_domain hChi) (fun x => @real_function_zero_off_support R XT chi x)).
have [DF hDF] := (@norm_class_firstP R X R^o NX NS GX GS setT F).1 hFull.
have [V [hV [hKV hChiV]]] := smooth_cutoff_neighbourhood_plateau hChi.
have hVal x : V x -> F x = u x.
  by move=> hx; rewrite /F /chi hChiV // scale1r.
have hOK x : U x -> K x by move=> hx; exact: ltW hx.
have hAgreement x : U x -> DF x = D x.
  move=> hx.
  have hxV := hKV x (hOK x hx).
  have hVX := (@norm_domain_interior_neighbourhood R X NX GX V x).2
    (open_nbhs_nbhs (conj hV hxV)).
  have [d [hd hVd]] := hVX.
  have [b [hb hOb]] := @hO x (hKO x (hOK x hx)).
  pose e := Num.min d b.
  have he : 0 < e by rewrite /e lt_min hd hb.
  have hN y : NX y < e -> V (x+y) /\ O (x+y).
    by rewrite /e lt_min=> /andP [hd' hb']; split; [exact: hVd|exact: hOb].
  have hF := @norm_class_one_differential R X R^o NX NS setT F DF hDF x Logic.I.
  have hDu := @norm_class_one_differential R X R^o NX NS O u D hD x (hKO x (hOK x hx)).
  have hFu := @norm_differential_local_agreement R X R^o NX NS GX
    setT O F u x (DF x) e he (fun y hy => conj (fun _ => (hN y hy).2) (fun _ => Logic.I))
    (fun y hy _ => hVal (x+y) (hN y hy).1) hF.
  exact: (@norm_differential_unique R X R^o NX NS GX GS O u x (DF x) (D x) hFu hDu).
have [hLP hOsc] := @gt_7_17_class_one_ball_oscillation R n p r c F DF hn hp hr hDF.
pose G y := NX (@gt_classical_gradient R n DF y).
have hEq : measure_almost_everywhere mu [set y : T | G y = f y].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> x hx.
  rewrite /G; congr (NX _).
  by apply/ffunP=> i; rewrite /gt_classical_gradient !ffunE (hAgreement x hx).
have hAlmost : measure_almost_equal mu (total_scalar_function G) (total_scalar_function f).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hEq)=> x hx.
  exists (G x); split=> //; by rewrite hx.
have hP := (@total_scalar_lp_finite_equivalence R T mu hm p G).1 hLP.
have hPg := @measure_lp_function_almost_equal R T R^o NS GS mu hm p
  (total_scalar_function G) (total_scalar_function f) hP hAlmost.
have hLf := (@total_scalar_lp_finite_equivalence R T mu hm p f).2 hPg.
split=> // x y hx hy.
have h := hOsc x y hx hy.
have hE := @total_scalar_lp_norm_almost_equal R T mu hm p%:E G f hLP hLf hEq.
by rewrite (hVal x (hKV x (hOK x hx))) (hVal y (hKV y (hOK y hy))) /len /finite_total_scalar_lp_norm hE in h.
Qed.
End MorreyLocal.
