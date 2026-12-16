(** OpenAI (2026), Lemma 7.2. The height bound on each inner disc and the charge on its enlargement. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior ContactMetric DilationMetric DilationChart SelectionLaws FailureBaseMetric FailureChartCell FailureBaseSelection PatchVariation SelectionChart FailureCountIdentify FailureCountChoice FailureCountGrowth FailureBaseCount FailureWindowFit FailureGraphControl SelectionMeasure FailureChargeBound FailureCountDefect TotalVariation FailureCountControl FailureChargeConstants InwardCutCost InwardCutoffProfile FailureHeightMass FailureTotalMass FailureCutRates FailureChargeComparison FailureHeightFunction FailureHeightNormal MeanHeightBound FailureChargeLengths FailureChargeOuter FailureChargeInner FailureHeightStart FailureChargePair FailureChartFacts FailureRateConstants FailureRateTransfer FailureRadialLengths.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureRateConclusion.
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
  (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (integral : is_local_integral_varifold V)
  (start : @aer_failure_bounds R m l p q U V Q r)
  (geom : patch d k) (win0 : win) (fit : testmass)
  (dp : 0 < D) (hh : 0 <= h <= 1/2) (hd : h <= D) (db : D0 <= D) (dd : (3 <= d)%N)
  (jf : jet (disk 80) f d 1 D) (mf : minimal (disk 80) f)
  (thin : 4* k* H0 <= 1) (tiny : 2* ell <= 1)
  (profile : aer_inward_profile w dw M)
  (bounds : metric) (select : law) (bn : 0 <= B0).
Variable sigma : set (X m) -> \bar R.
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
Variables (j0 : nat) (C t0 eps e u u1 L : R).
Local Notation kappa := (1/(4* j0%:R)).
Local Notation alpha := (delta/1024).
Local Notation vol0 := ((Q%:R+1)* omega*2^+m).
Local Notation seed := (1/(4* price)).
Local Notation rules := (@aer_failure_rate_constants R m n Q j0 k C A fee
  (vol0* C0^+2) t0 seed eps e u u1 L).
Local Notation pos := (fun z : bundle => pi (set_val z)).
Local Notation bulk z := (F @^-1` cb n (g z) (ell/4096)).
Local Notation height2 := (fun z : bundle => (N n (pos z-F z))^+2).
Local Notation massint z I0 := (is_measure_integral
  (measure_restrict V0 (bulk z)) (real_total_integrand height2) I0%:E).
Hypotheses (facts : @aer_failure_chart_facts R m l p q f y ell U V P0 G0 k Q kappa
  C t0 h tube Xi P sigma)
  (kp : 1 <= k) (a1 : 1 <= A) (epsp : 0 < eps) (law0 : rules)
  (d1 : D <= 1) (le : ell <= u1) (be : b <= u1) (lb : ell^+j0 <= b)
  (eu : ell <= u) (hu : h <= u* alpha) (ha : h <= alpha).

(** Source for [aer_failure_rate_conclusion]: blueprint ce:failed,
    eq:ce:physicalparameters. Both conclusions concern the
    same surface and the same restriction of the varifold. *)
Theorem aer_failure_rate_conclusion :
    fail -> forall z, N m (y-z) < 30* ell ->
      (charge (cell z (ell/8)) <= mass0%:E)%E /\
      exists I0, massint z I0 /\ eps* b^+2* ell^+2* ell^+m <= I0.
Proof.
move=> bad z near.
have ch := aer_failure_facts_coordinates facts.
have context := aer_failure_facts_selection facts.
have zero := aer_failure_facts_minimal facts.
have height := aer_failure_facts_height facts.
have variation0 := aer_failure_facts_variation facts.
have h1 : 0 <= h <= 1.
  by apply/andP; split; [exact (andP hh).1|have := (andP hh).2; lra].
have [Z [values first pay inner]] := @aer_failure_charge_pair R m l T p q frame f y ell U V P0 G0 k A0 DM DC
  tube Xi P B0 t Q d s h D D0 M w dw ep es yy fy ch ctrl context integral start geom
  win0 fit dp h1 hd db dd jf mf zero thin tiny height profile bounds select bn sigma variation0
  C0 b A v0 v1 mp bp hb c1 c2 dv dv1 budget close scale
  (aer_failure_facts_point facts) (aer_failure_facts_support facts) bad.
have an := le_trans (ler0n R 2) (aer_failure_metric_large bounds).
have [_ _ rr _ _] := aer_failure_charge_lengths ep.
have [_ cn pp] := @aer_failure_charge_positive R m Q k A0 B0 M (delta/256) delta an bn (andP rr).1.
have ap := (andP (@aer_failure_radial_fraction R)).1.
have ds : 0 <= h/alpha <= u.
  apply/andP; split; first exact (divr_ge0 (andP hh).1 (ltW ap)).
  by rewrite ler_pdivrMr.
have d2 : h/alpha <= 1.
  rewrite ler_pdivrMr; last exact ap.
  by rewrite (mul1r alpha); exact ha.
have dx : h <= h/alpha* alpha by rewrite divfK ?gt_eqF.
have one : ell <= 1.
  by apply: le_trans _ tiny; rewrite mulr_natl mulr2n lerDl (ltW ep).
have up := @aer_failure_rate_transfer R m l T p q frame f y ell U V P0 G0 k Q j0
  C t0 h tube Xi P sigma ep ctrl facts C0 s b A eps e u u1 (h/alpha) es yy fy
  integral start hh hb pay le (introT andP (conj bp be)) lb (introT andP (conj ep eu))
  one ds d2 dx Z fee L values (le_trans ler01 a1) (mulr_ge0 cn (ltW pp)) (ltW epsp)
  d D kp dd geom (introT andP (conj (ltW dp) d1)) jf mf inner seed law0 first.
have z0 : core 30 z by rewrite /metric_closed_ball /= inner_metric_distanceE; exact (ltW near).
have zz : core 66 z.
  rewrite /metric_closed_ball /= inner_metric_distanceE; apply: le_trans (ltW near) _.
  by rewrite ler_pM2r // ler_nat.
split; first exact (pay z zz).
have [_ _ mass] := @values z zz.
exists (Z z* ell^+m); split.
- by rewrite [delta* ell]mulrAC mul1r in mass.
rewrite -[eps* b^+2* ell^+2]mulrA.
exact (ler_wpM2r (exprn_ge0 m (ltW ep)) (up z z0)).
Qed.
End FailureRateConclusion.
