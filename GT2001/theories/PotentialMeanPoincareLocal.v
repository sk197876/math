(** Gilbarg and Trudinger (2001), (7.45), p. 164.
    The local extension by a cutoff preserves the mean and both
    Lebesgue norms on the original ball. *)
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
From Federer Require Import MeasureIntegralUP SummableIncreasingLimits SummableRealFunctionUP.
From GT2001 Require Import SobolevClassicalGradient.
From GT2001 Require Import PotentialMeanPoincareBall.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanPoincareLocal.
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
Local Notation v := (omega*r^+n).
Local Notation L f := (total_scalar_lp mu p%:E f).
Local Notation len f := (finite_total_scalar_lp_norm mu p%:E f).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable O : set X.
Variable hO : forall x, O x -> norm_domain_interior NX O x.
Variables (u : X -> R^o) (D : X -> Hom X R^o).
Local Notation f := (fun y : T => NX (@gt_classical_gradient R n D y)).


(** Source for [gt_7_45_local_class_one_ball_mean_poincare]:
    GT, (7.45), localised to a neighbourhood of the closed ball. *)
Theorem gt_7_45_local_class_one_ball_mean_poincare :
  (0 < n)%N -> 1 <= p -> 0 < r -> K `<=` O ->
  is_norm_class_one_field NX NS O u D ->
  exists a : R, Int u a /\ L (fun x => u x-a/v) /\ L f /\
    len (fun x => u x-a/v) <= (2:R)^+n*r*len f.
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
have [a [hA [hLPF [hLPG hBound]]]] :=
  @gt_7_45_class_one_ball_mean_poincare R n p r c F DF hn hp hr hDF.
have eqVal x (hx : U x) : F x=u x := hVal x (hKV x (hOK x hx)).
have hAE := @measure_restrict_almost_everywhere_set R T Leb hLeb U.
have hInt : Int u a.
  apply: (@summable_total_almost_equal_integral R T mu hm F u _ hA).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAE)=> x hx.
  exact: eqVal x hx.
have hTransfer (z w : T -> R) : L z -> (forall x, U x -> z x=w x) ->
    L w /\ len z=len w.
  move=> hz hEq.
  have hEqA : measure_almost_everywhere mu [set x | z x=w x].
    apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAE)=> x hx.
    exact: hEq x hx.
  have hAlmost : measure_almost_equal mu (total_scalar_function z) (total_scalar_function w).
    apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hEqA)=> x hx.
    exists (z x); split=> //; by rewrite hx.
  have hP := (@total_scalar_lp_finite_equivalence R T mu hm p z).1 hz.
  have hPw := @measure_lp_function_almost_equal R T R^o NS GS mu hm p
    (total_scalar_function z) (total_scalar_function w) hP hAlmost.
  have hw := (@total_scalar_lp_finite_equivalence R T mu hm p w).2 hPw.
  split; first exact hw.
  by rewrite /finite_total_scalar_lp_norm
    (@total_scalar_lp_norm_almost_equal R T mu hm p%:E z w hz hw hEqA).
have [hLPU hEQF] := hTransfer _ _ hLPF (fun x hx=> congr1 (fun t : R => t-a/v) (eqVal x hx)).
have hGradEq x (hx : U x) : NX (@gt_classical_gradient R n DF x) = f x.
  congr (NX _); apply/ffunP=> i.
  by rewrite /gt_classical_gradient !ffunE (hAgreement x hx).
have [hLPD hEQG] := hTransfer _ _ hLPG hGradEq.
by exists a; split=> //; split=> //; split=> //; rewrite -hEQF -hEQG.
Qed.
End MeanPoincareLocal.
