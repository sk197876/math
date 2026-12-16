(** OpenAI (2026), proof of Proposition 4.3.
    Recentring in the case of a zero curvature bound. *)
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
From OpenAI2026aer Require Import InwardCellCharts ContactHigher ContactSlope.
From Federer Require Import NormMetric NormRegularityLocal InnerNormTopologyAdapters
  NormClassOneRestriction NormClassOneActualField NormBoundedLinearTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContactFlatCharts.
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
Variables (S : set X) (A Q : set Y) (psi : T -> V).
Local Notation ob := (@metric_open_ball R Y).
Local Notation ball l := (ob 0 (33* l/8)).
Local Notation change := (@aer_inward_change R T NT).
Local Notation frames := (@aer_inward_shifted_frames R n m S Q psi j).
Local Notation cls := (@aer_inward_derivatives R T V NT N GT GN).
Hypotheses (jp : (3 <= j)%N) (qa : Q `<=` A)
  (frame : aer_inward_normal_gauge S A psi j 0).

(** Source for [aer_contact_flat_frames]: blueprint
    eq:st:gauge, eq:st:gauge-bound and eq:ct:child-parameter.
    For a vanishing curvature bound the original frame gives
    a normal gauge at every centre. *)
Lemma aer_contact_flat_frames : frames 0.
Proof.
have [F [D [reg field span orth high]]] := frame.
have first : (1 <= j-2)%N by rewrite -(leq_add2r 2) (subnK (leq_trans (leqnSn 2) jp)).
move=> z P G0 l ci lt room.
have [_ opn _ _ into] := @aer_inward_shifted_ball R m z P G0 l ci lt.
pose f := aer_inward_affine z P.
have sub : ball l `<=` (f @^-1` A).
  by move=> x bx; exact (@qa _ (room _ (into _ bx))).
have int x (bx : ball l x) := (norm_domain_interior_neighbourhood GT (ball l) x).2
  ((inner_norm_openP hA (ball l)).1 opn x bx).
pose B0 := fun x => F (f x).
pose J := fun x => hom_comp (D (f x)) P.
have smooth := @aer_inward_preimage_class R T ZV NT oz GT gz z P G0 ci A F _ reg.
have cr := @norm_class_open_restriction R T ZV NT oz GT gz _ (ball l) B0 _ sub int smooth.
have dr x (bx : ball l x) : has_norm_differential NT oz (ball l) B0 x (J x).
  have dex := @aer_inward_preimage_differential R T ZV NT oz GT gz z P G0 ci A F x _
    (norm_class_one_differential field (sub _ bx)).
  exact (norm_differential_restrict sub (int _ bx) dex).
have classe := (@norm_class_firstP R T ZV NT oz GT gz _ _).1 (norm_class_lower first cr).
have one := @norm_class_one_actual_field R T ZV NT oz GT gz (ball l) B0 J classe dr.
exists B0,J; split=> //.
- by move=> x bx; exact (span _ (sub _ bx)).
- by move=> x bx; exact (orth _ (sub _ bx)).
move=> x bx u v.
have bound := high _ (sub _ bx) (P u) v.
by rewrite /B0 /J hom_compE expr2 !mul0r; rewrite expr2 !mul0r in bound.
Qed.

Variable M0 : T -> Hom T V.
Hypotheses (reg : norm_class GT GN A psi j) (high : cls A psi j 0)
  (iso : forall x, Q x -> forall u, N (M0 x u) = NT u).
Local Notation charts := (@aer_inward_signed_charts R n m S Q psi M0 j).

(** Source for [aer_contact_flat_charts]: blueprint
    eq:sx:signed:derivatives and eq:st:centre. The first
    differential of the original chart is isometric. Translation
    preserves the vanishing of every higher differential. *)
Theorem aer_contact_flat_charts r : charts 0 r.
Proof.
move=> z l _ lp room.
pose I := hom_of_linear (linear_id T).
have bd v : NT (I v) <= (6/5)*NT v.
  change (is_true (NT v <= (6/5)*NT v)).
  by apply: (ler_peMl (inner_norm_nonnegative hA _)); lra.
have ci : change I I by constructor.
have [_ opn _ _ into] := @aer_inward_shifted_ball R m z I I l ci lp.
have near : Q z by apply: room; rewrite /metric_open_ball /= mdistxx mulr_gt0.
exists I,I; split; first exact ci.
- by move=> u; exact (@iso _ near u).
- pose f := aer_inward_affine z I.
  have sub : ball l `<=` (f @^-1` A).
    by move=> x bx; exact (@qa _ (room _ (into _ bx))).
  have int x (bx : ball l x) := (norm_domain_interior_neighbourhood GT (ball l) x).2
    ((inner_norm_openP hA (ball l)).1 opn x bx).
  have smooth := @aer_inward_preimage_class R T V NT N GT GN z I I ci A psi _ reg.
  have cr := norm_class_open_restriction sub int smooth.
  have bound := @aer_contact_higher R T V NT N GT GN A psi j 0 z I (ball l)
    (lexx _) reg high bd sub cr.
  by rewrite mulr0 in bound.
exact (@aer_contact_flat_frames z I I l ci lp room).
Qed.
End ContactFlatCharts.
