(** OpenAI (2026), Lemma 8.1. The local signed estimate throughout the covering. *)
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
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate ChartVariation InwardAverage InwardRecentre
  InwardAffine InwardRecentreMass InwardOpenChart.
From OpenAI2026aer Require Import ChartCoordinates.
From Federer Require Import InnerConvex CoveringFamilyUP MeasureRestriction.
From OpenAI2026aer Require Import InwardShiftedVariation InwardHigher InwardSignedCentre
  InwardVerticalSigned InwardOpenSurface InwardOpenVarifold InwardOpenMeasure
  InwardOpenSigned ChartRestriction.
From Federer Require Import NormalConeUP TangentConeUP.
From OpenAI2026aer Require Import InwardShiftedSigns InwardSignedCell
  WeightedImage SignedExcessRates.
From Federer Require Import RealExponentialUP RealExponentialSealed.
From Allard Require Import AllardLocalIntegralDensity.
From OpenAI2026aer Require Import InwardShiftedEstimate InwardCellCharts
  InwardCutoffProfile InwardWeightEstimate InwardCollarDepth InwardMesh
  InwardCover InwardCellWeights InwardChartFamily BaseDistance InwardChartRadius.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardFamilySigns.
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
Variable k : R.
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation nu := (measure_pushforward p weight).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D true).
Local Notation tau := (fun Z => (proj tilt Z + proj ref Z)%E).
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (ob y r)).
Hypotheses (geo : aer_selection_tube k S Xi D true V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Variables (j q : nat) (k1 kappa C t0 b : R).
Hypotheses (surface : @is_euclidean_submanifold R n m j S)
  (reg : norm_class GT GN A psi j).
Local Notation carrier := (U `&` measure_support weight).
Hypotheses (kp : 0 < k1) (kk : k <= k1) (bn : 0 <= b) (small : 2*k1*b < 1).
Hypothesis centre : @aer_inward_signed_centre R n m j q k1 kappa C t0.
Local Notation mass := (aer_mass_excess S nu Ha (q%:R:R)).
Local Notation back := (aer_chart_lift phi psi Q).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation rate := (@aer_signed_rate R).
Variables (r h L : R) (d : nat) (M : R).
Local Notation t := (aer_inward_interior r h).
Local Notation l := (aer_inward_mesh r h L).
Variables (a : nat) (z : 'I_a -> Y) (f df : R -> R).
Hypotheses (rp : 0 < r) (hp : 0 < h) (tiny : 8*h <= 1) (large : 1 <= L)
  (profile : aer_inward_profile f df M)
  (cover : aer_inward_cover r t l L z) (room : 20 <= L).
Local Notation mesh := (@aer_inward_mesh_size R r h L rp hp tiny large).
Variables (s rho : X -> R) (u : X -> X).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho)
  (in0 : forall x, NT x < r -> Q x).
Local Notation space0 := (@aer_inward_family_room R m n r h L a z
  rp hp tiny large cover S W A Q phi psi chart U s rho u dist normal in0 qa room).
Local Notation wide i := (ob (z i) (5* l)).
Local Notation outer i := (patch (z i) (4*(5* l))).
Local Notation v := (@aer_inward_cell_test R m r h L d M a z f).
Local Notation signed := (@aer_inward_cell_signed R m r h L d M a z f df
  rp hp tiny large profile cover).
Hypotheses (charts : @aer_inward_signed_charts R n m S Q psi M0 j k1 r)
  (height : forall x, carrier x -> s (p x) < r^+2 -> N (x-p x) <= b).
Variables (sigma : set Y -> \bar R) (c : R).
Hypotheses (var : aer_chart_variation S V Q phi psi q sigma)
  (high : forall i, (sigma (wide i) <= c%:E*tau (outer i))%E).


(** Source for [aer_inward_family_signs]: blueprint eq:in:bulksigned.
    Use Theorem 3.1 on each of the cells satisfying both
    smallness conditions at the given level. The parameter c
    is the coefficient in the local variation estimate. *)
Theorem aer_inward_family_signs (i : 'I_a) (y x e w : R) :
  tau (outer i) = y%:E ->
  mass (back (v i)) x -> int (proj tilt) (back (v i)) e ->
  int (proj ref) (back (v i)) w ->
  forall t, t0 <= t -> (1+c)*y <= exp0 (-t)* l^+m -> l+b <= exp0 (-(kappa*t)) ->
  2*(x/2) <= e/2+C*(w/2)+exp0 (-rate q t)*exp0 (-t)* l^+m.
Proof.
move=> eqn mx ie iw.
have [/andP[lp _] /andP[_ tr] _ _] := mesh.
have [big inside] := space0.2 i.
have sub : wide i `<=` cb (z i) (4*(5* l)).
  move=> g near; apply: (le_trans (ltW near)).
  exact (ler_peMl (mulr_ge0 (ler0n R 5) (ltW lp)) (ltac:(by rewrite ler1n) : (1:R) <= 4)).
have near := subset_trans sub big.
have size := le_trans (aer_inward_cover_range cover i) tr.
have [I [G [ci iso diff gauge]]] := @charts (z i) l size lp near.
have local0 g (cg : carrier g) (hit : (psi @` wide i) (p g)) : N (g-p g) <= b.
  apply: (@height g cg).
  by move: hit=> [x0 wx <-]; exact (inside _ (sub _ wx)).
have yy : (tau (outer i) <= y%:E)%E by rewrite eqn.
have low := high i; rewrite eqn -EFinM in low.
have off := @aer_inward_cell_tent_support R m r h L d M a z f i.
exact (@aer_inward_shifted_estimate R n m k S U tube Xi D V P W A Q phi psi M0 C0
  geo chart cq qa cm dc dm (z i) I G l ci lp near j q k1 kappa C t0 b
  surface reg iso diff gauge kp kk bn small local0 centre sigma (v i)
  x e w y c var (signed i).1 off low yy mx ie iw).
Qed.
End InwardFamilySigns.
