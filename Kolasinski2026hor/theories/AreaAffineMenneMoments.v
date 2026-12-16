(** MK2, Lemma 7.6. Use the actual L1 norms of the
    affine error and its gradient in Menne's estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric InnerNormedTopology
  HilbertFormCompactness RealNormUP FiniteCoordinates EuclideanBallVolume
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP TotalLoneSummability TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification SobolevGradientLength SobolevLonePassage.
From Menne2013 Require Import AffineGradientCoordinates NonnegativeMomentRestriction.
From MK2 Require Import DirichletGradientLength.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AffineMenneMoments.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable a : T.
Local Notation B r := [set x : T | NX (x-a) < r].
Local Notation hB r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation N W p := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation J := [the finType of ('I_m * 'I_k)%type].
Local Notation ex := (@coordinate_basis R m).
Local Notation Int W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).

Theorem mk2_7_6_menne_affine_moments (r : R) (u : X -> Y) (F : X -> H) (P0 : Y) (P1 : H) :
  (0 < m)%N -> 0 < r ->
  (forall j, L (B r) (2:R) (fun x => u x j)) ->
  (forall i j, L (B r) (2:R) (fun x => F x (ex i) j) /\
    has_weak_derivative (hB r) (gt_one_coordinate_multiindex i)
      (fun x => u x j) (fun x => F x (ex i) j)) ->
  let U x := NY (u x-(P1 x+P0)) in
  let H x := NH (F x-P1) in
  L (B r) (1:R) U /\ L (B r) (1:R) H /\
  Int (B r) U (N (B r) (1:R) U) /\ Int (B r) H (N (B r) (1:R) H).
Proof.
move=> hm0 hr hu hF U V.
have [hA hB'] := @menne_3_6_affine_gradient_coordinates R m k a r 2 u F P0 P1 hm0 hr
  (ltr1n R 2) hu hF.
pose W := B r.
pose mass := @euclidean_unit_ball_volume R m*r^+m.
have hMass0 : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
have hMass : mu W setT=mass%:E.
  rewrite /measure_restrict setIT.
  have e : W = [set z : T | `|z-a| < r] by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have hU : L W (2:R) U.
  exact: (@gt_sobolev_gradient_length_lp R T k (mu W) (hm W) 2 (ler1n R 2) _ hA).
have [hV _] := @mk2_6_11_hilbert_gradient_norm_from_coordinates R m k (mu W) (hm W) 2 (ler1n R 2)
  (fun x => F x-P1) (fun z : J => (hB' z.1 z.2).1).
have embed f : L W (2:R) f -> L W (1:R) f.
  exact: (@gt_7_5_finite_mass_lone R T (mu W) (hm W) 2 (ltr1n R 2) mass f hMass0 hMass).
have hu1 := embed U hU.
have hv1 := embed V hV.
split; first exact hu1.
split; first exact hv1.
split.
- exact: (@menne_3_6_nonnegative_lone_integral R T (mu W) (hm W) U (fun x => inner_norm_nonnegative hY _) hu1).
exact: (@menne_3_6_nonnegative_lone_integral R T (mu W) (hm W) V (fun x => inner_norm_nonnegative hH _) hv1).
Qed.
End AffineMenneMoments.
