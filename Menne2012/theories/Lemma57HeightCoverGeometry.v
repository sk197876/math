(** Menne (2012), proof of Lemma 5.7(8), pp. 33–34.
    The point on the nearby full fibre lies within twelve
    times the selected radius. The vertical distance bound
    therefore gives 24 times that radius plus the height at
    the selected point. The mass bound is the same application
    of 3.12(1) as in the Menne (2010) height estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom CoveringFamilyUP MetricClosedBalls EuclideanBallVolume EuclideanLebesgueDimensions
  MeasureUP MeasureBasic LipschitzUP RealMetricBackground.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import ApproximationStatement.
From Menne2012 Require Import Approximation315HeightNear Approximation315HeightCoverGeometry
  Lemma57ComparisonNear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeightCoverGeometry.
Variables (R : realType) (m k Q : nat).
Local Notation IP k := (@euclidean_inner_productP R k).
Local Notation E := (R_n R (m+k)).
Local Notation X := (inner_metric_space (IP (m+k))).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation N := (inner_norm (IP (m+k))).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Variables (T : projection_grassmann R (m+k) m)
  (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Hypothesis projections : menne_3_14_projections T p q.
Local Notation Tm := (set_val T : Hom E E).
Local Notation pm := (p : X -> Y).
Variables (mu : set X -> \bar R) (C H : set X) (F : set Y) (fibre : Y -> set X).
Variables (a c y : Y) (rho t lambda L : R) (d : X -> real_line_metric R) (g : Y -> R).
Local Notation B := (metric_closed_ball c t).
Local Notation E5 := (metric_closed_ball c (5*t) `&` metric_closed_ball a rho).
Local Notation X5 := (H `&` (pm @^-1` E5)).
Local Notation transverse x z := (N ((z-x)-Tm (z-x)) <= L*N (Tm (z-x))).

Theorem menne2012_5_7_8_enlarged_ball :
  is_measure mu -> H `<=` C -> 0 <= L <= 1 -> 0 < t -> 6*t <= lambda*rho -> (B `&` F) y ->
  (forall z, fibre y z -> C z /\ p z = y /\ d z <= g y) ->
  (forall x, H x -> mdist (p x : Y) y <= lambda*rho -> exists2 z, fibre y z & transverse x z) ->
  is_metric_lipschitz_bound C d (Num.sqrt 2) ->
  (mu (\bigcup_(z in fibre y) metric_closed_ball z (12*t)) <= ((Q%:R+1)*omega*(12*t)^+m)%:E)%E ->
  (forall x, X5 x -> d x <= 24*t+g y) /\
  (mu X5 <= (((Q%:R+1)*(12:R)^+m)%:E) * Leb B)%E.
Proof.
move=> measure_mu H_C L_range t0 small y_in fibre_info nearby d_lip mass.
have [L0 L1] := andP L_range.
have p_fibre z hz := (fibre_info z hz).2.1.
have zero_near x z : X5 x -> fibre y z -> transverse x z ->
    (0:R) <= L*mdist (p x : Y) (p z)+0.
  by move=> _ _ _; rewrite addr0; exact: mulr_ge0 L0 (mdist_ge0 _ _).
have [_ volume] := @menne_3_15_height_enlarged_ball R m k Q T p q projections mu H F fibre
  a c y rho t lambda L (fun _ => 0) (fun _ => 0) measure_mu L_range t0 small y_in
  p_fibre nearby zero_near mass.
split; last exact: volume.
move=> x [Hx [px_c _]].
have first : mdist (p x : Y) c <= 5*t by rewrite metric_sym; exact: px_c.
have second : mdist c y <= t := y_in.1.
have close : mdist (p x : Y) y <= 6*t.
  have compare := le_trans (metric_triangle (p x : Y) c y) (lerD first second).
  lra.
have [z hz flat] := nearby x Hx (le_trans close small).
have [Cz [pz dz]] := fibre_info z hz.
have h := @menne2012_5_7_8_comparison_near R m k T p q C d g L projections d_lip x z
  (H_C x Hx) Cz (ltac:(by rewrite pz)) flat.
rewrite pz in h.
have root2 : Num.sqrt (2:R) <= 2.
  have twoE : Num.sqrt ((2:R)^+2) = 2 by rewrite sqrtr_sqr ger0_norm ?ler0n.
  have squares : (2:R) <= (2:R)^+2 by rewrite expr2 -natrM ler_nat.
  by rewrite -[2 in leRHS]twoE ler_sqrt ?exprn_ge0 ?ler0n.
have d0 := mdist_ge0 (p x : Y) y.
have p0 : 0 <= 1+L by rewrite addr_ge0 ?ler01.
have p2 : 1+L <= 2 by lra.
have compare := ler_pM (sqrtr_ge0 (2:R)) p0 root2 p2.
have estimate := ler_pM (mulr_ge0 (sqrtr_ge0 (2:R)) p0) d0 compare close.
apply: le_trans h _; rewrite lerD2r; lra.
Qed.

End ComparisonHeightCoverGeometry.
