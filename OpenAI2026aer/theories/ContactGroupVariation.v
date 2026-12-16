(** OpenAI (2026), proof of Proposition 4.3.
    Apply the scalar estimate on a single group. *)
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
From Federer Require Import CoveringFamilyUP EuclideanBallVolume
  EuclideanLebesgueDimensions MeasureBasic NormDifferentialDirectional.
From OpenAI2026aer Require Import InwardScalarCells InwardSelection ChartVariation
  DilationChart DilationMetric DilationFamily DilationRoom SelectionBounds
  SelectionLaws DensityCount ContactGroupInteger.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GroupVariation.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Variables (k A0 L0 : R).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation R0 s := ((s^+m)^-1).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H) (curved : bool)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation nu := (measure_pushforward p weight).
Local Notation count := (@aer_density_count R n m U V p P).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D curved).
Local Notation tau := (fun Z => (proj tilt Z + proj ref Z)%E).
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (ob y r)).
Local Notation ch y r := (aer_dilation_chart y r A M0 W phi psi C0).
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Variables (L t0 r l : R).
Hypotheses (ow : open W) (large : 5* l <= r) (rl : r <= L0)
  (bounds : aer_base_metric_bounds A M0 Q r A0 L0)
  (law : aer_patch_count_law n m k A0 L0 L t0)
  (ap : 0 < A0) (lp : 0 < l).
Local Notation s := (5* l).
Local Notation low := (A0^-1*euclidean_unit_ball_volume R m).
Local Notation wide y := (patch y (4*s)).
Local Notation level := (fun (y : Y) (a : R) =>
  aer_selection_chart A0 L0 S (patch y a) (patch y (4*a)) a (ch y a)).
Local Notation picked y e q := (aer_selected_patch k A0 S V P (ch y s) s e L q).
Local Notation wrong q := [set x | count x <> ((q%:R)%:E)].
Local Notation bad y q := (patch y (4* l) `&` wrong q).
Local Notation bound e := ((5:R)^+m*(A0*(2*(L*e)))).
Local Notation cost q := (K+A0*((8+4*q%:R)*L)).


Local Notation loss := (@aer_inward_scalar_constant R m k A0 L).
Local Notation tv q rho := (aer_chart_variation S V Q phi psi q rho).
Local Notation select := (@aer_inward_cell_selection R n m k A0 L0 S U tube Xi D
  curved V P W A Q phi psi M0 C0 geo chart qa cm dc dm L t0 r l ow large rl bounds law ap lp).
Local Notation vary := (@aer_inward_cell_variation R n m k A0 L0 S U tube Xi D
  curved V P W A Q phi psi M0 C0 geo chart qa cm dc dm L t0 r l ow large rl bounds law lp).


(** Source for [aer_contact_group_variation]: blueprint
    eq:ct:group-budget. Choose the scalar ball so that the
    majority ball is concentric. Its radius is one fifth of
    the scalar radius. The propagated integer is identified
    on that ball itself. *)
Theorem aer_contact_group_variation (y : Y) (q q0 : nat) (delta u : R) :
    cb y (4*s) `<=` Q -> (q <= q0)%N -> delta <= 1/2 -> 0 <= L ->
    0 <= u -> u/ l^+m <= t0 -> 2*bound (u/ l^+m) < low ->
    (tau (wide y) <= u%:E)%E ->
    (Ha (patch y l `&` wrong q) <= delta%:E * Ha (patch y l))%E ->
    exists rho, tv q rho /\
      (rho (ob y s) <= (loss*(1+q0%:R)*u)%:E)%E.
Proof.
move=> room qle small ln un ut gap high many.
pose e := u/ l^+m.
have vp := exprn_gt0 m lp.
have en : 0 <= e := divr_ge0 un (ltW vp).
have price : 0 <= e <= t0 by apply/andP.
have energy : (tau (wide y) <= (e* l^+m)%:E)%E by rewrite /e divfK ?gt_eqF.
have [_ [j [pick err]]] := @select y e room price energy.
have lr : l <= r by apply: le_trans large; move: lp; lra.
have inc : cb y (4* l) `<=` Q.
  by move=> x close; apply: room; apply: (le_trans close); move: lp; lra.
have chart0 := aer_dilation_selection_chart lp chart cm dc dm ow qa bounds lr rl inc.
have vol := aer_patch_volume_bounds chart0 ap.
have sub : patch y l `<=` patch y (4* l).
  by move=> _ [x hx <-]; exists x=> //; apply: (lt_trans hx); move: lp; lra.
have eqn := @aer_contact_group_integer R X Ha (patch y l) (patch y (4* l))
  count q j delta low (A0*euclidean_unit_ball_volume R m) (bound e) (l^+m)
  (@hausdorff_measure_is_measure R X m) sub small vp gap vol many err.
rewrite eqn in pick.
have [rho var] := aer_chart_variation_exists q geo chart cq qa cm dc dm.
exists rho; split=> //.
have charge := @vary y e q rho room price energy pick var.
have [nn /andP[cn cap]] := @aer_inward_scalar_cost R m k A0 L ap ln q.
have pos : (0 <= (cost q)%:E)%E by rewrite lee_fin.
have step := le_trans charge (lee_wpmul2l pos high).
apply: (le_trans step); rewrite -EFinM lee_fin.
apply: (ler_wpM2r un); apply: (le_trans cap).
by apply: (ler_wpM2l nn); rewrite lerD2l ler_nat.
Qed.
End GroupVariation.
