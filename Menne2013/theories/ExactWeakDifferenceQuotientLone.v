(** Menne (2013), Lemma 3.6, p. 725. Apply the integral
    comparison on strict concentric subballs and exhaust the
    original quotient domain U(a,r-h). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume Hom InnerProductUP
  InnerNorm InnerNormInequalities InnerConvex InnerMetric InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormClassOneUP FiniteCoordinates
  RealMetricBackground MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction EllipticInwardBalls
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  TotalScalarLpUP SummableRealFunctionUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification.
From Menne2013 Require Import InteriorLoneRestriction InteriorValueLoneBound.
From Menne2013 Require Import BallWeakDifferenceQuotient WeakDifferenceQuotientLone NonnegativeLoneExhaustion.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExactWeakDifferenceQuotientLone.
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
Local Notation RT := (real_line_metric R).
Local Notation J := [set t : RT | t \in `[0,1]].
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Variable a : T.
Local Notation B r := [set x : T | NX (x-a) < r].
Local Notation hB r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu r := (measure_restrict Leb (B r)).
Local Notation hm r := (measure_restrict_is_measure hLeb (B r)).
Local Notation I r f c := (is_measure_integral (mu r) (real_total_integrand f) c%:E).
Local Notation L2 r := (total_scalar_lp (mu r) (2:R)%:E).

Theorem menne_3_6_weak_quotient_lone_bound (r h : R) (z : X)
    (u : X -> Y) (F : X -> H) b :
  (0 < m)%N -> 0 < h -> h < r -> NX z <= h ->
  (forall j, L2 r (fun x => u x j)) ->
  (forall i j, L2 r (fun x => F x (ex i) j) /\
    has_weak_derivative (hB r) (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (ex i) j)) ->
  I r (fun x => NH (F x)) b ->
  exists c, I (r-h) (fun x => NY (h^-1*:(u (z+x)-u x))) c /\ c <= b.
Proof.
move=> hm0 hh hhr hz hu hWeak hb.
have [_ [_ [c hc]]] := @menne_3_6_ball_weak_difference_quotient R m k a r h z u F hm0 hh hhr hz hu hWeak.
exists c; split; first exact hc.
pose s := r-h.
have hs : 0 < s by rewrite /s subr_gt0.
have hs2 : 0 < s/2 by rewrite divr_gt0 ?ltr0n.
have [delta [hD [_ hSmall]]] := @elliptic_positive_radii_decrease R (s/2) hs2.
pose t i := s-delta i.
have ht0 i : 0 < t i by have [h0 h1] := andP (hD i); rewrite /t; lra.
have hts i : t i < s by have [h0 _] := andP (hD i); rewrite /t; lra.
have hSub i : B (t i) `<=` B s by move=> x hx; exact: lt_trans hx (hts i).
have hM i := @gt_ball_lebesgue_measurable R m a (t i).
have hCut i := @measure_restrict_measurable R T Leb (B s) (B (t i)) (hM i).
have hCov : measure_almost_everywhere (mu s) [set x : T | exists K, forall i, (K <= i)%N -> B (t i) x].
  apply: (@measure_almost_everywhere_mono R T (mu s) (hm s) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb (B s)))=> x hx.
  have hx0 : 0 < s-NX (x-a) by rewrite subr_gt0; exact hx.
  have [K hK] := hSmall _ hx0.
  exists K=> i hi.
  have hD' := hK i hi.
  change (is_true (NX (x-a) < t i)); rewrite /t; lra.
pose q (x : T) := NY (h^-1*:(u (z+x)-u x)).
have hq0 x : 0 <= q x := inner_norm_nonnegative hY _.
apply: (@menne_3_6_nonnegative_lone_exhaustion R T (mu s) (hm s)
  (fun i => B (t i)) q c b hq0 hc hCut hCov).
move=> i.
have eR : measure_restrict (mu s) (B (t i))=mu (t i).
  apply: funext=> E; rewrite /measure_restrict; congr (Leb _).
  by apply/seteqP; split=> x; [move=> []|move=> [hx hE]; split; [exact: hSub i x hx|split]].
rewrite eR.
have [ci [hi _]] := @menne_3_4_nonnegative_moment_restrict R T Leb hLeb (B s) (B (t i)) q c (hSub i) (hM i) hq0 hc.
exists ci; split; first exact hi.
have hZ : t i+NX z < r by have h' := hts i; rewrite /s in h'; lra.
have eQ : q = (fun x : T => NY (h^-1*:(u (x+z)-u x))) by apply: funext=> x; rewrite /q [z+x]addrC.
rewrite eQ in hi.
exact: (@menne_3_6_weak_quotient_lone_bound_inner R m k a r (t i) h z u F b ci
  hm0 (ht0 i) hh hz hZ hu hWeak hb hi).
Qed.
End ExactWeakDifferenceQuotientLone.
