(** OpenAI (2026), Lemma 8.1. The variation bound and the sum of the signed masses. *)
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
  RadialWeights BaseDistance InwardChartRadius InwardCutoffProfile InwardWeightEstimate
  InwardCollarDepth InwardMesh InwardCover InwardCellWeights InwardChartFamily
  InwardFamilyMass InwardAverage ChartVariation InwardDual.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardBundleMass.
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
Local Notation carrier := (U `&` measure_support weight).
Local Notation back := (aer_chart_lift phi psi Q).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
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
Hypotheses (far : forall y, S y -> ~ W y -> r^+2 <= s y) (dp : (0 < d)%N).
Local Notation G := (@aer_inward_weight_constant R m L d M).
Local Notation H0 := ((4*(L+1))^+m*2^+d).
Local Notation w := (fun i => aer_phi d r (NT (z i)^+2)).
Variable a0 : R.
Local Notation scale := (a0*r^+2).
Local Notation poly y := (aer_phi d r (s y)).
Local Notation patch0 := (psi @` Q).
Local Notation W0 i := (scale*G*w i).
Variables (q : nat) (sigma : set Y -> \bar R) (c : R).
Local Notation mass := (aer_mass_excess S nu Ha (q%:R:R)).
Local Notation bulk := (fun y => scale*aer_inward_bulk d r h f (s y)).
Local Notation dual := (@aer_inward_bulk_bound R X S s r nu Ha (q%:R:R)).
Hypotheses (an : 0 <= a0) (cn : 0 <= c)
  (var : aer_chart_variation S V Q phi psi q sigma)
  (high : forall i, (sigma (wide i) <= c%:E*tau (outer i))%E).


(** Source for [aer_inward_bundle_mass]: blueprint eq:in:bulkvariation
    and eq:in:bulksigned. Use the same variation estimate for
    every multiplier bounded by the bulk weight. Recover the
    signed mass by adding the masses of the pieces. *)
Theorem aer_inward_bundle_mass (x : 'I_a -> R) (E0 C : R) :
  0 <= E0 -> 2^+d*c*H0 <= C ->
  (forall i, tau (outer i) = (x i)%:E) ->
  (\sum_i scale*w i*x i) <= H0*E0 ->
  dual bulk (C*E0) /\
    exists b : 'I_a -> R, (forall i, mass (back (v i)) (b i)) /\
      mass bulk (\sum_i W0 i*b i).
Proof.
move=> en cost eqn sum.
have [na [nr [ma [mr vt]]]] := var.
have [_ [_ [_ [_ [_ [integral [_ [proper smooth]]]]]]]] := geo.
have [mn [mm [bn [bm [fn [fm ae]]]]]] :=
  @aer_inward_patch_measures R m n S W A phi psi chart C0 M0 cm dc dm
    U k tube V Q P cq qa integral proper smooth.
have charge i : (sigma (wide i) <= (c*x i)%:E)%E.
  by move: (high i); rewrite eqn -EFinM.
have sn := mulr_ge0 an (sqr_ge0 r).
split.
- exact (@aer_inward_family_dual R m n r h L d M a z f df rp hp tiny large profile cover
    S W A Q phi psi chart U s rho u dist normal far in0 qa dp room
    nu Ha cq mn mm bn bm fn fm ae na nr ma mr q%:R sigma vt
    scale c H0 E0 C x sn cn en cost charge sum).
exact (@aer_inward_family_masses R m n r h L d M a z f df rp hp tiny large profile cover
  S W A Q phi psi chart U s rho u dist normal far in0 qa dp
  nu Ha cq mn mm bn bm fn fm ae na nr ma mr q%:R scale).
Qed.
End InwardBundleMass.
