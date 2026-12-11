(** Giusti (2003), section 8.5 and Theorem 10.3. Choose a
    spherical chart patch on which the transformed constant form
    is close to its value at the centre, as required in (10.8). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerNormTopologyAdapters InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology
  NormOpenDomainLaws EuclideanCoordinateMetric EuclideanNormClosedBalls MetricClosedBalls EuclideanCoordinateSplit
  EuclideanDistributionMeasureContext CurrentMapDifferential
  Hom SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticCoefficientContinuity
  EuclideanRankOneInner RealMetricBackground BorelFunctionUP.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryHalfBall BallBoundaryChartRegularity
  BallBoundaryChartLipschitz BoundaryChartEnergyIntegral BoundaryChartConstantCoefficient
  BoundaryFrozenPatch BoundaryCoefficientMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartFrozenDomain.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation RT := (real_line_metric R).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Local Notation F := (S_m H R^o 2).
Local Notation rank := (@euclidean_rank_one_hom R n.+1 k).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation D := (@current_map_differential R n.+1 n.+1 strip chart).
Variables (A : F) (M c : R).
Hypotheses (hM : 0 <= M) (hA : (op A <= M%:E)%E) (hc : 0 < c)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation Aflat := (@giusti_8_5_chart_coefficient R n k r D (fun _ => A)).
Local Notation A0 := (Aflat 0).
Local Notation c0 := (c*(3^-1)^+2).
Local Notation ball d := [set x : E | NX x < d].

Theorem giusti_10_3_frozen_constant_ball_chart :
  small `<=` strip /\
  0 < c0 /\
  (forall v w, c0*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A0 (rank v w) (rank v w)) /\
  exists d m l (C : X -> F),
    0 < d /\ d <= r/3 /\ 0 < m /\ 0 <= l /\ (op A0 <= m%:E)%E /\
    (forall x, ball d x -> C x = Aflat x) /\
    (forall x, (op (C x) <= m%:E)%E) /\
    (forall p q, is_borel_function (fun x : E => (elliptic_form_value (C x) p q : RT))) /\
    (forall x, ball d x -> (op (A0-C x)%R <= (c0/2)%:E)%E) /\
    (forall x y, ball d x -> ball d y -> (op (C y-C x)%R <= (l*NX (y-x))%:E)%E) /\
    (forall x, ball d x -> forall v w,
      c0*(NX v)^+2*(NY w)^+2 <= elliptic_form_value (C x) (rank v w) (rank v w)).
Proof.
have hr2 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have hHalf : r/2 < r by rewrite ltr_pdivrMr ?ltr0n // mulrDr !mulr1 ltrDl.
have hStrip : small `<=` strip.
  move=> x hx.
  change (inner_norm (@euclidean_inner_productP R n) (@coordinate_tail R n x) < r).
  rewrite -inner_norm_topologyE.
  exact: lt_trans hx hHalf.
split; first exact: hStrip.
have hc0 : 0 < c0 by rewrite mulr_gt0 // exprn_gt0 // invr_gt0 ltr0n.
split; first exact: hc0.
pose K : set E := [set x | NX (x-0) <= r/4].
have hr4 : 0 < r/4 by rewrite divr_gt0 ?ltr0n.
have hFourth : r/4 < r/2.
  have e : r/2 = r/4+r/4 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  by rewrite e ltrDl.
have hKC : compact K.
  have hK0 := @euclidean_norm_closed_ball_compact R n.+1 (0:XT) (r/4).
  have hImg := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R n.+1)) hK0.
  have eK : ((fun x : XT => (x : E)) @` metric_closed_ball (0:XT) (r/4)) = K.
    apply/seteqP; split=> x.
    + move=> [y hy <-].
      by move: hy; rewrite euclidean_norm_closed_ballE.
    move=> hx; exists (x : XT)=> //.
    by move: hx; rewrite euclidean_norm_closed_ballE.
  by rewrite eK in hImg.
have hK0 : K (0:X) by change (NX ((0:X)-0) <= r/4); rewrite subrr inner_norm0 ltW.
have hKS : K `<=` small.
  move=> x hx.
  have hXnorm : `|x : E| < r/2.
    rewrite inner_norm_topologyE.
    change (is_true (NX (x-0) <= r/4)) in hx.
    rewrite subr0 in hx.
    exact: le_lt_trans hx hFourth.
  have e := @euclidean_splitK R n x.
  set zx := @euclidean_split R n x in e.
  have hJ : `|(@euclidean_join R n zx) : E| < r/2 by rewrite e.
  have [hz _] := @giusti_8_5_flat_half_ball_coordinates R n r zx.1 zx.2 hJ.
  exact: hz.
have [m0 [l [hm0 [hl [hBound [hLip hR]]]]]] := @giusti_10_3_constant_form_chart_coefficients
  R n k r hr K hKC hKS hStrip A M c hM hA hc hRank.
split; first exact: hR hK0.
have [d [hd hF]] := @giusti_10_1_frozen_shifted_patch R X H NX NH GX GH Aflat 0 (r/4) l c0 hr4 hl hc0 hLip.
have [hDin [hOsc hCont]] := @hF 0 0 ltac:(by rewrite inner_norm0 ler01)
  ltac:(by rewrite normr0).
have hDin' x (hx : ball d x) : K x.
  by move: (@hDin x ltac:(by move: hx; rewrite /= subr0)); rewrite scale0r addr0.
have hOsc' x (hx : ball d x) : (op (A0-Aflat x)%R <= (c0/2)%:E)%E.
  by move: (@hOsc x ltac:(by move: hx; rewrite /= subr0)); rewrite scale0r addr0.
have eC : (fun x => Aflat (x+0*:0)) = Aflat by apply: funext=> x; rewrite scale0r addr0.
have eD : [set x : X | NX (x-0) < d] = ball d.
  apply: funext=> x.
  change ((is_true (NX (x-0) < d)) = (is_true (NX x < d))).
  by rewrite subr0.
rewrite eD eC in hCont.
have hDOpen : @open XT (ball d).
  rewrite openE=> x hx.
  apply: (@norm_domain_interior_neighbourhood R X NX GX (ball d) x).1.
  have e : ball d = [set y : X | NX (y-0) < d] by rewrite eD.
  rewrite e; apply: (@norm_open_ball_domain_interior R X NX GX 0 d x).
  by rewrite subr0.
pose m := m0+1.
have hm : 0 < m.
  apply: lt_le_trans (@ltr01 R) _.
  by rewrite /m lerDr.
have hmB : m0 <= m by rewrite /m lerDl ler01.
have hDop x (hx : ball d x) : (op (Aflat x) <= m%:E)%E.
  exact: le_trans (@hBound x (@hDin' x hx)) (lee_tofin hmB).
have hmA0 : (op A0 <= m%:E)%E := le_trans (@hBound 0 hK0) (lee_tofin hmB).
have [C [hOn [hOff hBorel]]] := @giusti_10_3_chart_coefficient_extension
  R n.+1 k (ball d) Aflat A0 m hDOpen (ltW hm) hDop hCont.
have hThird : r/4 < r/3.
  have e : r/3 = r/4+r/12 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  by rewrite e ltrDl divr_gt0 ?ltr0n.
have hd2 : d <= r/3.
  case: (lerP d (r/3))=> // hBad.
  pose x := (r/3)*:(@coordinate_basis R n.+1 ord0).
  have hNx : NX x = r/3 by rewrite /x inner_normZ euclidean_coordinate_unit_norm mulr1 ger0_norm
    ?divr_ge0 ?ltW ?ler0n.
  have hxD : ball d x by change (NX x < d); rewrite hNx.
  have hx := @hDin' x hxD.
  by move: hx; rewrite /K /= subr0 hNx leNgt hThird.
exists d,m,l,C; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //.
split.
- move=> x; case: (pselect (ball d x))=> hx; [by rewrite hOn //; exact: hDop hx | by rewrite hOff].
split=> //; split.
- by move=> x hx; rewrite hOn //; exact: hOsc' hx.
split.
- by move=> x y hx hy; rewrite !hOn //; exact: (@hLip x y (@hDin' x hx) (@hDin' y hy)).
by move=> x hx v w; rewrite hOn //; exact: (@hR x (@hDin' x hx) v w).
Qed.
End BoundaryChartFrozenDomain.
