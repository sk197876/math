(** OpenAI (2026), Lemma 7.2. The two estimates at all centres and the point of failure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom Bilinear HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact EuclideanBallVolume MeasureBasic
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative NearestTube
  ProjectionMass ReferenceWeight TubeTilt SelectionChart BaseDistance InwardChartRadius
  ChartCoordinates InwardDistance InwardDistancePatch InwardDistanceBounds.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
From Federer Require Import MetricDensities PositiveMetricDensityCarrier MeasureAlmostUP
  InnerNearestUP InnerConvex InnerNormTopologyAdapters NormRegularityLocal NormRegularityOperations.
From Federer1959 Require Import NearestPointDisplacements.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import InnerNormInequalities MeasureSupportLaws.
From OpenAI2026aer Require Import FailureTent InitialInfluence TentGeometry CurvaturePower.
From OpenAI2026aer Require Import OpenTube BorelJacobian ChartRestriction InwardOpenSurface LiftCurvature.
From Allard Require Import AllardLocalFirstVariation.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import CriticalManifoldClassLaws EuclideanSubmanifoldUP
  EuclideanRectangularAdjoint NormLinearDomainLaws InnerClosedBallConvex MetricClosedBalls.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedJet GluedMinimal GluedProper
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior ContactMetric DilationMetric DilationChart SelectionLaws FailureBaseMetric FailureChartCell FailureBaseSelection PatchVariation SelectionChart FailureCountIdentify FailureCountChoice FailureCountGrowth FailureBaseCount FailureWindowFit FailureGraphControl SelectionMeasure FailureChargeBound FailureCountDefect TotalVariation FailureCountControl FailureChargeConstants InwardCutCost InwardCutoffProfile FailureHeightMass FailureTotalMass FailureCutRates FailureChargeComparison FailureHeightFunction FailureHeightNormal MeanHeightBound FailureChargeLengths FailureChargeOuter FailureChargeInner FailureHeightStart.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureChargePair.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (f : E m -> E l) (y : X m) (ell : R).
Local Notation g := (@aer_glued_graph R m l p q 0 f).
Local Notation hor := (fun z : X n => (p (z-0) : X m)).
Local Notation vert := (fun z : X n => (q (z-0) : X l)).
Local Notation gap := (fun z : X n => N l (vert z-f (hor z))).
Local Notation disk t := (@metric_open_ball R (X m) y (t* ell)).
Local Notation S := (g @` disk 79 : set (X n)).
Local Notation S0 := (g @` disk 72 : set (X n)).
Local Notation pn := (@federer1959_nearest_point R n (closure S)).
Local Notation p0 := (@federer1959_nearest_point R n (closure S0)).
Local Notation W := (hor @^-1` disk 72).
Local Notation U1 := (@aer_failure_window R m l p q y (f y) (76* ell) (ell/2)).
Local Notation U0 := (U1 `&` (pn @^-1` W)).
Local Notation K := (@aer_failure_carrier R m l p q y (f y) (74* ell) (ell/4)).
Local Notation cyl r := (@aer_cylinder R m l 0 p q r).
Local Notation patch := (@aer_failure_graph_patch R m l p q f y ell).
Local Notation H := (Hom (E n) (E n)).
Local Notation J := (Hom (E n) H).

Variable U : set (X n).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation V0 := (@allard_local_open_restrict R n m U U0 V).
Local Notation mu0 := (@local_varifold_weight R n m U0 V0).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Variables (P0 G0 : Hom (E m) (E m)) (k : R).
Local Notation Dom0 := (disk 72).
Local Notation T0 := (@aer_inward_affine R (E m) y P0).
Local Notation T1 := (@aer_inward_inverse R (E m) y G0).
Local Notation chi := (fun z : X n => T1 (hor z)).
Local Notation psi := (fun x : X m => g (T0 x)).
Local Notation dom := (T0 @^-1` Dom0 : set (X m)).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation K0 := (cb m 0 (70* ell)).
Local Notation data := (@aer_failure_chart_data R m l p q f y ell P0 G0 k).
Local Notation bundle := (@metric_subset R GB (pi @^-1` U0)).
Local Notation F := (fun z : bundle => p0 (pi (set_val z))).
Local Notation proj w := (measure_pushforward F (measure_with_density V0 (real_total_integrand w))).
Local Notation nu := (measure_pushforward p0 mu0).
Local Notation Ha := (@hausdorff_measure R (X n) m).
Local Notation ref Xi := (@aer_tube_weight R n m S0 U0 Xi (fun _ => 0) true).
Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation blk z t := (psi @` ob m (T1 z) t : set (X n)).
Local Notation MO := (Hom (E m) (E n)).
Local Notation CO := (Hom (E n) (E m)).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Variables (A0 : R) (DM : E m -> MO) (DC : E n -> CO).
Local Notation metric := (@aer_failure_base_metric R m l p q f y ell P0 G0 k A0 DM DC).
Local Notation sys z a := (aer_dilation_chart (T1 z) a dom DM W chi psi DC).
Local Notation frame0 z a := (aer_selection_chart A0 A0 S0 (blk z a)
  (blk z (4* a)) a (sys z a)).
Local Notation core t := (cb m y (t* ell)).

Variables (tube : @aer_nearest_tube R n m S0 U0 k)
  (Xi : E n -> J) (P : E n -> H).
Local Notation geo := (aer_selection_tube k S0 Xi (fun _ => 0) true V0 P).
Local Notation D1 := (proj (aer_tube_tilt tube)).
Local Notation Lambda := (proj (ref Xi)).
Local Notation tau := (fun A => (D1 A + Lambda A)%E).
Local Notation l0 := ((2:R)^+m).
Local Notation cost1 := (l0*(1+l0* k^+2)).
Variables (B0 t : R).
Local Notation loss q0 := (cost1+A0*((8+4* q0%:R)* B0)).
Local Notation law := (aer_patch_count_law n m k A0 A0 B0 t).
Local Notation chartvar j0 := (@aer_chart_variation R n m S0 U0 V0 K0 chi psi j0).
Local Notation wide z a := (blk z (4* a)).
Local Notation local0 z a := (ob m (T1 z) a).

Variables (Q d : nat) (s h D D0 M : R) (w dw : R -> R).
Local Notation r := (512* s).
Local Notation H0 := (h* ell).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation vol := ((Q%:R+1)* omega*2^+m*256^+m).
Local Notation win := (@aer_failure_window_fit R m l p q f y ell U V r h).
Local Notation testmass := (@aer_fit_patch_mass R m l p q 0 U V Q r ell y D0).
Local Notation cut := (@aer_failure_charge_cost R m Q k M).
Local Notation coef := (@aer_failure_charge_coefficient R m Q k A0 B0 M).
Local Notation choose a := (@aer_failure_count_choice R m Q k A0 B0 vol t (cut a) a).
Hypotheses (ep : 0 < ell) (es : ell <= s) (yy : N m y <= s) (fy : N l (f y) <= s)
  (ch : data) (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (context : geo) (integral : is_local_integral_varifold V)
  (start : @aer_failure_bounds R m l p q U V Q r)
  (geom : patch d k) (win0 : win) (fit : testmass)
  (dp : 0 < D) (hh : 0 <= h <= 1) (hd : h <= D) (db : D0 <= D) (dd : (3 <= d)%N)
  (jf : jet (disk 80) f d 1 D) (mf : minimal (disk 80) f)
  (zero : forall z, S0 z -> aer_mean_field Xi z = 0)
  (thin : 4* k* H0 <= 1) (tiny : 2* ell <= 1)
  (height : forall x, U0 x -> measure_support mu0 x -> N n (x-p0 x) <= H0)
  (profile : aer_inward_profile w dw M)
  (bounds : metric) (select : law) (bn : 0 <= B0).
Variable sigma : set (X m) -> \bar R.
Hypothesis variation0 : chartvar Q sigma.
Local Notation cell z u := (cb m (T1 z) u).
Local Notation charge X0 := ((sigma X0 + tau (psi @` X0))%E).

Local Notation delta := ((1:R)/4096).
Local Notation price := (@aer_failure_charge_price R m Q delta).
Local Notation fee := (coef (delta/256)* price).
Local Notation bend := (aer_mean_height_coefficient m%:R k 0).
Variables (C0 b A v0 v1 : R).
Local Notation beta := (b^+2* ell^+2).
Local Notation mass0 := (A* b^+2* ell^+m).
Local Notation hh0 Z := (@aer_failure_height_function R m l p q f y ell U V delta Z).
Local Notation fail := (exists x, [ /\ measure_support mu x, cyl r x,
  disk 64 (hor x) & b* ell < gap x ]).
Hypotheses (mp : (0 < m)%N) (bp : 0 < b) (hb : h = C0* b)
  (c1 : choose (1/4) v0) (c2 : choose (delta/256) v1)
  (dv : D <= v0) (dv1 : D <= v1) (budget : coef (1/4)* C0^+2 <= A)
  (close : H0 <= delta* ell/8) (scale : 32* bend*((delta/8)* ell)^+2 <= 1).

(** Source for [aer_failure_charge_pair]: blueprint ce:failed,
    eq:ce:limits and eq:ce:limitfrequency. The same function
    of the centre supplies the initial height and the inner
    mass estimate. The outer bound is independent of it. *)
Theorem aer_failure_charge_pair :
    (forall x, U0 x -> p0 x = pn x) ->
    (forall x, U0 x -> (measure_support mu0 x <-> measure_support mu x)) ->
    fail ->
    exists Z, [ /\ hh0 Z, (exists x, core 66 x /\ (1/(4* price))* beta <= Z x),
      (forall z, core 66 z -> (charge (cell z (ell/8)) <= mass0%:E)%E) &
      forall z, core 66 z ->
        (charge (cell z (delta* ell/384)) <= (fee*(Z z/ell^+2)* ell^+m)%:E)%E ].
Proof.
move=> point support bad.
have [_ _ rr _ _] := aer_failure_charge_lengths ep.
have cap0 : (1:R)/2 <= 4 by lra.
have cap := le_trans (andP rr).2 cap0.
have [Z values] := @aer_failure_height_function_exists R m l p q f y ell U V
  k Xi P delta ep cap ctrl tube context.
have an := le_trans (ler0n R 2) (aer_failure_metric_large bounds).
have [_ _ pp] := @aer_failure_charge_positive R m Q k A0 B0 M (delta/256) delta an bn (andP rr).1.
have small : 0 <= H0 <= ell.
  by apply/andP; split; [exact (mulr_ge0 (andP hh).1 (ltW ep))|
    exact (ler_piMl (ltW ep) (andP hh).2)].
have near : h <= delta/4.
  have close0 := close.
  rewrite [delta* ell/8]mulrAC (ler_pM2r ep) in close0.
  have extend (x : R) : 0 < x -> x/8 <= x/4 by move=> xp; lra.
  exact (le_trans close0 (extend _ (andP rr).1)).
exists Z; split=> //.
- exact (@aer_failure_height_start R m l T p q frame f y ell U V k tube Xi P Q d
    s H0 mp ep es yy fy ctrl integral start geom context zero small thin height
    delta Z rr scale values b h bp pp near win0 point support bad).
- move=> z zz.
  exact (@aer_failure_charge_outer R m l T p q frame f y ell U V P0 G0 k A0 DM DC
  tube Xi P B0 t Q d s h D D0 M w dw ep es yy fy ch ctrl context integral start geom
  win0 fit dp hh hd db dd jf mf zero thin tiny height profile bounds select bn sigma variation0
    z v0 C0 b A zz c1 dv hb budget).
move=> z zz.
exact (@aer_failure_charge_inner R m l T p q frame f y ell U V P0 G0 k A0 DM DC
  tube Xi P B0 t Q d s h D D0 M w dw ep es yy fy ch ctrl context integral start geom
  win0 fit dp hh hd db dd jf mf zero thin tiny height profile bounds select bn sigma variation0
    z v1 Z mp zz c2 dv1 close scale values).
Qed.
End FailureChargePair.
