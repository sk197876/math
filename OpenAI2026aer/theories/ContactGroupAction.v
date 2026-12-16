(** OpenAI (2026), proof of Proposition 4.3.
    Integrate the signed excess over a small node. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartRestriction InwardOpenSurface OpenTube TiltBlock ShapeTrace.
From Federer Require Import MeasureRestriction NormClassOneRestriction
  NormDifferentialLocal NormLinearDomainLaws NormBoundedLinearTopology
  NormMetric InnerNearestUP BorelRegularMeasureUP RadonMeasureUP.
From Allard Require Import AllardLocalIntegralDensity.
From OpenAI2026aer Require Import SeparationRestriction SeparationCount
  SeparationGroups ContactGroupTube NormalList ListMatching ConfigurationFibre
  DensityCount BorelJacobian.
From Federer Require Import NonnegativeSum.
From Federer Require Import CharacteristicBorel RealSubsetIntegralGraph
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUniqueness.
From Allard Require Import AllardLocalLimitStationary.
From OpenAI2026aer Require Import ContactGroupDomain ContactGroupIntegral
  WeightedImage RealIntegrals.
From OpenAI2026aer Require Import ContactGroupImage.
From Federer Require Import CompactSupportFunctionUP RadonCompactScalarIntegral
  CoveringFamilyUP MeasureBasic.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactGroupCharge ContactCombination
  ChartPullback InwardChartMass InwardAverage MassExcess CoordinateGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GroupAction.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation bundle A := (@metric_subset R GB (pt @^-1` A)).
Variables (S U W : set X) (k : R).
Local Notation base := (S `&` W).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation q := (@federer1959_nearest_point R n (closure base)).
Hypotheses (tube : @aer_nearest_tube R n m S U k) (ow : open W).
Variable V : set (bundle U) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation carrier := (U `&` measure_support mu).
Variables (Xi : E -> J) (D : E -> H) (curved : bool) (P : E -> H).
Hypothesis geo : aer_selection_tube k S Xi D curved V P.
Variable O : bool -> set X.
Hypothesis patch : @aer_contact_group_patch R n m S U W V O.
Local Notation oo b := (@aer_contact_group_open R n m S U W V O patch b).
Local Notation incl b := (@aer_contact_group_inside R n m S U W V O patch b).
Local Notation L := (bundle U).
Local Notation L0 b := (bundle (O b)).
Local Notation pos := (fun z : L => pt (set_val z)).
Local Notation V0 b := (@allard_local_open_restrict R n m U (O b) V).
Local Notation mu0 b := (@local_varifold_weight R n m (O b) (V0 b)).
Local Notation B0 b := (@aer_contact_group_tube R n m S U W k tube ow
  (O b) (oo b) (incl b)).
Local Notation i b := (@aer_contact_group_embed R n m S U W (O b) (incl b)).
Local Notation F := (fun z : L => p (pos z)).
Local Notation F0 b := (fun z : L0 b => q (pt (set_val z))).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation proj f :=
  (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation proj0 b f :=
  (measure_pushforward (F0 b) (measure_with_density (V0 b) (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation tilt0 b := (aer_tube_tilt (B0 b)).
Local Notation wt := (@aer_tube_weight R n m S U Xi D curved).
Local Notation wt0 b := (@aer_tube_weight R n m base (O b) Xi D curved).
Local Notation nu := (measure_pushforward p mu).
Local Notation nu0 b := (measure_pushforward q (mu0 b)).
Local Notation tau A := ((proj tilt A + proj wt A)%E).
Local Notation tau0 b A := ((proj0 b (tilt0 b) A + proj0 b (wt0 b) A)%E).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Variable W0 : set X.
Variables (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Hypotheses (chart : is_norm_coordinate_system GN GT S W0 A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W0 y -> has_norm_differential N NT W0 phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Variable K : set Y.
Hypotheses (ck : compact K) (kq : K `<=` Q) (kb : psi @` K `<=` base).
Local Notation area := (psi @` Q).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r area)).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Local Notation back := (aer_chart_lift phi psi Q).
Local Notation back0 := (aer_chart_lift phi psi K).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation val0 := (@radon_value R Y).
Variable q0 : bool -> nat.
Local Notation mass b := (aer_mass_excess base (nu0 b) Ha ((q0 b)%:R:R)).

(** Source for [aer_contact_group_lift]: blueprint
    eq:ct:group-budget-sum. Extension by zero gives the same
    test for the original patch and the smaller one. *)
Lemma aer_contact_group_lift (w : Y -> R) :
    (forall x, ~ K x -> w x = 0) -> back0 w = back w.
Proof.
move=> off; apply: funext=> y.
case: (pselect ((psi @` K) y))=> py.
- have hit : area y.
    by move: py=> [x kx <-]; exists x=> //; exact (@kq _ kx).
  by rewrite (aer_chart_lift_on _ _ py) (aer_chart_lift_on _ _ hit).
rewrite (aer_chart_lift_off _ _ py).
case: (pselect (area y))=> sy; last by rewrite (aer_chart_lift_off _ _ sy).
rewrite (aer_chart_lift_on _ _ sy); symmetry; apply: off.
move: sy py=> [x qx <-] out; rewrite (norm_coordinate_cancel chart (@qa _ qx)).
by move=> kx; apply: out; exists x.
Qed.

(** Source for [aer_contact_group_action]: blueprint
    eq:ct:group-budget-sum. The tilt and the reference charge
    split by restriction. The reference volume occurs once
    for each copy counted by the list. *)
Theorem aer_contact_group_action (w : Y -> R) (Q0 : nat)
    (C : R) (far : set Y -> \bar R) :
    (q0 true + q0 false = Q0)%N ->
    probe w -> (forall x, `|w x| <= 1) -> (forall x, ~ K x -> w x = 0) ->
    exists a e d : bool -> R,
      (forall b, [ /\ mass b (back0 w) (a b),
        int (proj0 b (tilt0 b)) (back0 w) (e b) &
        int (proj0 b (wt0 b)) (back0 w) (d b) ]) /\
      @aer_contact_combination R Y (coord nu) (coord Ha) (coord (proj tilt))
        (coord (proj wt)) far Q0%:R C 0 w =
        (2*a true-e true-C*d true) + (2*a false-e false-C*d false).
Proof.
move=> sum test bound off.
have [_ [_ [_ [_ [_ [integral [_ [proper smooth]]]]]]]] := geo.
have [mn [mm [bn [bm [_ [fm _]]]]]] :=
  @aer_inward_patch_measures R m n S W0 A phi psi chart C0 M0 cm dc dm
    U k tube V Q P cq qa integral proper smooth.
have bp := closed_borel_set (compact_closed (@metric_hausdorff R X)
  (aer_chart_compact_image chart cq qa)).
have bw := aer_chart_lift_borel chart cq qa (continuous_borel_function test.1).
have eqn := aer_contact_group_lift off.
have out x (nx : ~ (psi @` K) x) : back w x = 0.
  by rewrite -eqn; exact (aer_chart_lift_off _ _ nx).
have high x : `|back w x| <= 1.
  case: (pselect (area x))=> px.
  - by rewrite (aer_chart_lift_on _ _ px).
  by rewrite (aer_chart_lift_off _ _ px) normr0 ler01.
have [n0 [e [d [hn he hd parts]]]] := @aer_contact_group_charges R n m
  S U W k tube ow V Xi D curved P geo O patch (psi @` K)
  (aer_chart_compact_image chart ck (subset_trans kq qa)) kb (back w) bw high out.
have [h ih] := @aer_inward_chart_integral R m n S W0 A Q phi psi chart cq qa
  Ha w 1 mm bm fm ler01 test bound.
have vh := radon_valueP (aer_chart_lift_integral mm (@bm _ bp) ih).
have vn := radon_valueP (aer_chart_lift_integral mn (@bn _ bp) hn).
have cf : continuous F := aer_projected_continuous smooth.
have price (u : L -> R) (v : R) (un : forall z, 0 <= u z)
    (src : int (proj u) (back w) v) : val0 (coord (proj u)) w = v.
  have md := @aer_weighted_image_measure R L X V integral.1.1 F u un.
  have mb := @aer_weighted_image_borel R L X V integral.1.1 integral.1.2 F cf u un _ bp.
  exact (radon_valueP (aer_chart_lift_integral md mb src)).
have ve := price _ _ (aer_tube_tilt_nonnegative tube) he.
have vd := price _ _ (@aer_tube_weight_nonnegative R n m S U Xi D curved) hd.
pose a b := n0 b-(q0 b)%:R*h.
exists a,e,d; split.
- move=> b; have [pn pe pd] := parts b.
  rewrite eqn; split=> //.
  exists (n0 b),h; split=> //.
  have vanish x (nx : ~ base x) : back w x = 0.
    by apply: out=> hit; exact (nx (@kb _ hit)).
  exact ((@real_subset_integral_total R X Ha base (back w) (back w) h%:E
    (fun _ _ => erefl) vanish).2 ih).
by rewrite /aer_contact_combination vn vh ve vd /a -sum natrD; ring.
Qed.
End GroupAction.
