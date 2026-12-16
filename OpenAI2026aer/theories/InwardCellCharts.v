(** OpenAI (2026), Lemma 8.1. Uniform bounds for the charts of the covering cells. *)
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
  BaseDistance InwardChartRadius InwardTangent InwardAffine InwardOpenChart
  InwardSignedCentre InwardHigher.
From OpenAI2026aer Require Import ChartCoordinates.
From Federer Require Import InnerConvex CoveringFamilyUP InnerNormedTopology
  EuclideanClosedSupportTubeNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCellCharts.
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
Variables (S W U : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Variable j : nat.
Local Notation ob := (@metric_open_ball R Y).
Local Notation wide z l := (ob z (5* l)).
Local Notation ball l := (ob 0 (33* l/8)).
Local Notation move0 z I := (fun x => psi (aer_inward_affine z I x)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).
Local Notation change := (@aer_inward_change R T NT).
Local Notation frame z I l k := (aer_inward_normal_gauge S (ball l) (move0 z I) j k).


(** Source for [aer_inward_shifted_frames]: blueprint eq:in:bulksigned
    and st:centre. At each new centre the connection of the frame
    of normal vectors vanishes. *)
Definition aer_inward_shifted_frames (k : R) :=
  forall (z : Y) (I G : Hom T T) (l : R), change I G ->
    0 < l -> wide z l `<=` Q -> frame z I l k.

(** Source for [aer_inward_signed_charts]: blueprint eq:in:bulksigned.
    The same derivative bound and normal frame estimates apply
    on all the balls. Each chart has isometric derivative at
    its centre. *)
Definition aer_inward_signed_charts (k r : R) :=
  forall (z : Y) (l : R), NT z <= r -> 0 < l -> wide z l `<=` Q ->
    exists I G : Hom T T,
      [ /\ change I G, (forall v, N (M0 z (I v)) = NT v),
        cls (ball l) (move0 z I) j k & frame z I l k ].

Variables (s rho : X -> R) (u : X -> X).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z))
  (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho) (origin : A 0)
  (reg : norm_class GT GN A psi j).

(** Source for [aer_inward_chart_constants]: blueprint eq:in:bulksigned
    and eq:sx:signed:derivatives. Fix the order first. The
    derivative bounds on the compact coordinate patch determine
    a constant independent of the number and sizes of the cells. *)
Theorem aer_inward_chart_constants :
  exists d K, 0 < d /\ 1 <= K /\ forall k r,
    K <= k -> r <= d -> aer_inward_shifted_frames k -> aer_inward_signed_charts k r.
Proof.
have [d [dp near]] :=
  @aer_inward_tangent_change R m n S W A phi psi chart C0 M0 cm dc dm U s rho u
    dist normal origin surface.
have c0 := (inner_norm_compact_topology_iff hA Q).1 cq.
have [K [kp bound]] := @aer_inward_shifted_bounds R T E NT N GT GN A psi Q j c0 qa reg.
exists d,K; split=> //; split=> // k r kk rd frames z l nz lp room.
have [_ [I [G [ci iso]]]] := near z (le_trans nz rd).
have [_ _ _ _ into] := @aer_inward_shifted_ball R m z I G l ci lp.
have smooth := @aer_inward_shifted_class R m n S W A phi psi chart z I G l ci lp
  (subset_trans room qa) j reg.
exists I,G; split=> //; last exact (frames z I G l ci lp room).
exact (bound k kk z I (ball l) (aer_inward_stretch ci)
  (fun x bx => room _ (into _ bx)) smooth).
Qed.
End InwardCellCharts.
