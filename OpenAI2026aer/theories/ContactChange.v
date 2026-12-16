(** OpenAI (2026), proof of Proposition 4.3.
    The changes of parameters in an inherited chart. *)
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
From Federer Require Import TensorUP Bilinear RealNormUP NormRegularityOperations
  NormDifferentialLocal NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws
  InnerNormInequalities NormOperatorNormUP ContinuousOperatorUP
  EuclideanRectangularAdjoint NormalConeUP.
From OpenAI2026aer Require Import InwardCellCharts ContactHigher.
From Federer Require Import NormMetric NormRegularityLocal InnerNormTopologyAdapters
  NormClassOneRestriction NormClassOneActualField NormBoundedLinearTopology
  NormDifferentialDirectional.
From OpenAI2026aer Require Import ContactInterior ContactFlatCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContactChange.
Variables (R : realType) (n m j : nat).
Local Notation c := (n-m)%N.
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation Z := (R_n R c).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R c).
Local Notation B := (@euclidean_inner_product R n).
Local Notation BZ := (@euclidean_inner_product R c).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation NZ := (inner_norm hZ).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GZ := (inner_norm_real_norm hZ).
Local Notation H := (Hom Z Z).
Local Notation ZV := (Hom Z V).
Local Notation O := (@euclidean_operator_norm R c c).
Local Notation G := (@euclidean_operator_norm_is_norm R c c).
Local Notation oz := (@euclidean_operator_norm R c n).
Local Notation gz := (@euclidean_operator_norm_is_norm R c n).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R c n)).
Local Notation opp := (continuous_operator_norm_laws (@euclidean_hom_operator_space R c c)).
Local Notation adj := (@euclidean_rectangular_adjoint R c n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation Id := (hom_of_linear (linear_id Z)).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (inner_metric_space hA).
Local Notation Nor S y := (inner_normal_cone N B S y).
Variables (S : set X) (A Q : set Y) (psi : T -> V) (M0 : T -> Hom T V).
Local Notation ob := (@metric_open_ball R Y).
Local Notation ball l := (ob 0 (33* l/8)).
Local Notation change := (@aer_inward_change R T NT).
Local Notation frames := (@aer_inward_shifted_frames R n m S Q psi j).
Local Notation cls := (@aer_inward_derivatives R T V NT N GT GN).
Local Notation charts := (@aer_inward_signed_charts R n m S Q psi M0 j).
Local Notation metric := (@aer_contact_interior_metric R n m A psi).
Hypotheses (qa : Q `<=` A) (reg : norm_class GT GN A psi j)
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).

(** Source for [aer_contact_change_flat]: blueprint
    eq:st:centre and eq:sx:signed:derivatives. The first
    differential is isometric throughout the inherited
    chart when the curvature bound vanishes. *)
Theorem aer_contact_change_flat r :
    (3 <= j)%N -> cls A psi j 0 -> metric 0 ->
    aer_inward_normal_gauge S A psi j 0 -> charts 0 r.
Proof.
move=> jp high near frame.
refine (@aer_contact_flat_charts R n m j S A Q psi jp qa frame M0 reg high _ r).
move=> x qx u; have ax := @qa _ qx.
have [M [di eqn]] := near x ax.
have same := norm_differential_unique GT GN (@dm x ax) di.
have bounded := eqn u.
rewrite !mul0r normr_le0 subr_eq0 in bounded.
by rewrite same (eqP bounded).
Qed.

Variables (W : set X) (phi : V -> T) (C0 : V -> Hom V T).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y)).
Variables (k k1 r : R).
Hypotheses (kn : 0 <= k) (near : metric k) (tiny : k*r <= 1/6).

(** Source for [aer_contact_change]: blueprint
    eq:st:centre and eq:ct:child-parameter. At every centre
    with k times its distance from zero at most one sixth,
    the isometric change and its inverse have norm bounded
    by six fifths. *)
Lemma aer_contact_change (z : Y) :
    A z -> NT z <= r -> exists P G : Hom T T,
      change P G /\ forall u, N (M0 z (P u)) = NT u.
Proof.
move=> az nz.
have [M [di bound]] := @near z az.
have same := norm_differential_unique GT GN (@dm z az) di.
have close v : `|N (M0 z v)-NT v| <= (1/6)*NT v.
  rewrite same; apply: (le_trans (bound v)).
  exact (ler_wpM2r (inner_norm_nonnegative hA _) (le_trans (ler_wpM2l kn nz) tiny)).
have [P [G0 [cancel0 cancel1 iso]]] :=
  @aer_inward_tangent_basis R m n S W A phi psi chart C0 M0 dc dm surface z az.
exists P,G0; split=> //; constructor=> // v.
- have le := close (P v); rewrite iso ler_norml in le.
  by move/andP: le=> [low _]; lra.
have le := close v; rewrite ler_norml in le.
have eqn := iso (G0 v); rewrite cancel1 in eqn.
by move/andP: le=> [_ upper]; have := inner_norm_nonnegative hA v; lra.
Qed.

(** Source for [aer_contact_change_charts]: blueprint
    eq:sx:signed:derivatives and eq:ct:child-parameter.
    The common upper bound is needed only for the normal
    frames and for twice the original curvature bound. *)
Theorem aer_contact_change_charts :
    2*k <= k1 -> cls A psi j k -> frames k1 -> charts k1 r.
Proof.
move=> kk high frame z l nz lp room.
have az : A z by apply: qa; apply: room; rewrite /metric_open_ball /= mdistxx mulr_gt0.
have [I [G0 [ci iso]]] := aer_contact_change az nz.
have [_ _ _ _ into] := @aer_inward_shifted_ball R m z I G0 l ci lp.
have smooth := @aer_inward_shifted_class R m n S W A phi psi chart z I G0 l ci lp
  (subset_trans room qa) j reg.
exists I,G0; split=> //; last exact (frame z I G0 l ci lp room).
have step := @aer_contact_higher R T V NT N GT GN A psi j k z I (ball l)
  kn reg high (aer_inward_stretch ci) (fun u bu => @qa _ (room _ (into _ bu))) smooth.
move=> i ij x d hd; apply: (le_trans (step i ij x d hd)).
have nn := mulr_ge0 (ler0n R 2) kn.
exact (lerXn2r _ nn (le_trans nn kk) kk).
Qed.
End ContactChange.
