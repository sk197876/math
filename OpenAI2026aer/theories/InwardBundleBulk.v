(** OpenAI (2026), Lemma 8.1. The bulk conclusion on a chosen covering. *)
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
From Federer Require Import RealPower.
From OpenAI2026aer Require Import RadialWeights InwardFamilySigns InwardDual
  InwardBundleMass InwardBundleEnergy InwardAggregate CollarConclusion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardBundleBulk.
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
Variables (j q : nat) (k1 J0 C t0 b : R).
Local Notation kappa := (1/(8*(2*J0+4))).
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
Hypotheses (far : forall y, S y -> ~ W y -> r^+2 <= s y) (dp : (0 < d)%N).
Local Notation G := (@aer_inward_weight_constant R m L d M).
Local Notation H0 := ((4*(L+1))^+m*2^+d).
Local Notation w := (fun i => aer_phi d r (NT (z i)^+2)).
Variable a0 : R.
Local Notation scale := (a0*r^+2).
Local Notation poly y := (aer_phi d r (s y)).
Local Notation patch0 := (psi @` Q).
Local Notation W0 i := (scale*G*w i).
Local Notation total g e := (int V (fun x => r^+2*(a0*poly (F x)*g x)) e).
Local Notation bulk := (fun y => scale*aer_inward_bulk d r h f (s y)).
Local Notation dual := (@aer_inward_bulk_bound R X S s r nu Ha (q%:R:R)).
Variables (B0 C1 : R).
Hypotheses (an : 0 <= a0) (one : a0*r^+m = 1) (cn : 0 <= c)
  (c1 : 2^+d*c*H0 <= C1) (c2 : 2*G*8^+m <= C1)
  (c3 : 2*G*(1+c)*H0 <= C1) (c4 : C <= C1).
Local Notation pow := (@real_power R).


(** Source for [aer_inward_bundle_bulk]: blueprint eq:in:bulkvariation
    and eq:in:bulksigned. Sum the local estimates without any
    enlargement of the coefficient of the tilt integral. *)
Theorem aer_inward_bundle_bulk (d0 E0 Z0 e : R) :
  total tilt E0 -> total ref Z0 ->
  (forall i, (tau (outer i) <= (e* l^+m)%:E)%E) ->
  (1+c)*e <= B0*pow d0 (3/2) -> l+b <= B0*pow d0 (1/4) ->
  dual bulk (C1*(E0+Z0)) /\
    exists A0, mass bulk A0 /\ aer_bulk_cells q B0 J0 t0 d0 r E0 Z0 C1 A0.
Proof.
move=> te tz energy size phys.
have [x [y [w0 [range eqn sum [ie pe] [iz pz]]]]] :=
  @aer_inward_bundle_charges R n m k S U tube Xi D V P W A Q phi psi geo chart cq qa
    r h L d M a z f df rp hp tiny large profile cover room s rho u dist normal in0
    far dp a0 an E0 Z0 e te tz energy.
have [/andP[lp _] _ _ _] := mesh.
have [_ _ gp] := @aer_inward_weight_constants R m L d M f df large profile.
have fn i : 0 <= w i <= 1 := aer_phi_bounds d r (sqr_ge0 _).
have wn i := mulr_ge0 (mulr_ge0 (mulr_ge0 an (sqr_ge0 r)) (ltW gp)) (andP (fn i)).1.
have en : 0 <= E0+Z0.
  apply: (addr_ge0 (le_trans _ pe) (le_trans _ pz)).
  - by apply: sumr_ge0=> i _; exact (mulr_ge0 (wn i) (ie i).1).
  by apply: sumr_ge0=> i _; exact (mulr_ge0 (wn i) (iz i).1).
have [act [m0 [mi mb]]] := @aer_inward_bundle_mass R n m k S U tube Xi D V P W A Q
  phi psi M0 C0 geo chart cq qa cm dc dm r h L d M a z f df rp hp tiny large
  profile cover room s rho u dist normal in0 far dp a0 q sigma c an cn var high x (E0+Z0) C1
  en c1 eqn sum.
split=> //; exists (\sum_i W0 i* m0 i); split=> //.
pose zero := (fun _ : 'I_a => (0:R)).
have range0 i : 0 <= x i+zero i <= e* l^+m by rewrite /zero addr0.
have sum0 : (\sum_i scale*w i*(x i+zero i)) <= H0*(E0+Z0).
  by under eq_bigr do rewrite /zero addr0.
apply: (@aer_inward_joint_totals R m a q r l a0 d0 E0 Z0 c G B0 C1 J0 t0
  w x zero m0 y w0 lp an one cn (ltW gp) fn (aer_inward_cover_total cover)
  H0 e (l+b) C range0 size phys en c2 c3 c4 sum0 (fun i => (iz i).1) pe pz).
move=> i; rewrite /zero addr0.
exact (@aer_inward_family_signs R n m k S U tube Xi D V P W A Q phi psi M0 C0
  geo chart cq qa cm dc dm j q k1 kappa C t0 b surface reg kp kk bn small centre
  r h L d M a z f df rp hp tiny large profile cover room s rho u dist normal in0
  charts height sigma c var high i (x i) (m0 i) (y i) (w0 i)
  (eqn i) (mi i) (ie i).2 (iz i).2).
Qed.
End InwardBundleBulk.
