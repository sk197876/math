(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    Starting with constant strongly elliptic coefficients, the
    transformed coefficients have the bounds, Lipschitz regularity
    and ellipticity needed on a compact spherical chart patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  EuclideanHomInnerCharts InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness
  NormDifferentialUP CurrentMapDifferential LipschitzUP MetricLipschitzCompactImage
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanRankOneInner.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BallBoundaryChartCoefficient BallBoundaryChartImage BoundaryChartEnergyIntegral BoundaryChartApproximation.
From Giusti2003 Require Import BoundaryChartDifferentialLipschitz BoundaryTransformedCoefficientBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartConstantCoefficient.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation hD := (@euclidean_hom_inner_productP R n.+1 n.+1).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation ND := (inner_norm hD).
Local Notation E := (inner_metric_space hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => (`|z|)%R)).
Local Notation r1 := (@euclidean_rank_one_hom R n.+1 k).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation D := (@current_map_differential R n.+1 n.+1 strip chart).
Variable K : set E.
Hypotheses (hK : compact K) (hSmall : K `<=` small) (hStrip : small `<=` strip).
Variable A : S_m H R^o 2.
Variables (M c : R).
Hypotheses (hM : 0 <= M) (hA : (op A <= M%:E)%E) (hc : 0 < c)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (r1 v w) (r1 v w)).
Local Notation Aflat := (@giusti_8_5_chart_coefficient R n k r D (fun _ => A)).

Theorem giusti_10_3_constant_form_chart_coefficients :
  exists M0 L0 : R, 0 <= M0 /\ 0 <= L0 /\
    (forall x, K x -> (op (Aflat x) <= M0%:E)%E) /\
    (forall x y, K x -> K y -> (op (Aflat y-Aflat x)%R <= (L0*NX (y-x))%:E)%E) /\
    (forall x, K x -> forall v w, c*(3^-1)^+2*(NX v)^+2*(NY w)^+2 <=
      elliptic_form_value (Aflat x) (r1 v w) (r1 v w)).
Proof.
have hC := @giusti_8_5_ball_chart_lipschitz R n r hr.
have hLip := hC.2.
have hKlip : is_metric_lipschitz K chart.
  exists 3; split; first by rewrite ltr0n.
  split; first by rewrite ler0n.
  by move=> x y hx hy; exact: @hLip x y (@hSmall x hx) (@hSmall y hy).
have hKC := @metric_lipschitz_compact_image R E E K chart hK hKlip.
have hKCS : chart @` K `<=` strip.
  move=> y [x hx <-]; exact: (@hStrip _ (@giusti_8_5_smaller_strip_preserved R n r x (@hSmall x hx))).
have [L [hL hLD]] := @giusti_8_5_chart_differential_lipschitz_on_compact R n r hr (chart @` K) hKC hKCS.
pose K0 : R := Num.sqrt (n.+1)%:R*3.
have hK0 : 0 <= K0 by rewrite /K0 mulr_ge0 ?sqrtr_ge0 ?ler0n.
have hChart j := @giusti_8_5_ball_boundary_chart_regular R n r hr j.
have hFD x : small x -> has_norm_differential NX NX strip chart x (D x).
  move=> hx; exact: (@current_map_differential_actual R n.+1 n.+1 strip chart hChart x (@hStrip x hx)).
have hKD x (hx : K x) : ND (D (chart x)) <= K0.
  have hSm := @giusti_8_5_smaller_strip_preserved R n r x (@hSmall x hx).
  exact: (@giusti_8_5_spherical_differential_hilbert_norm R n r (chart x) (D (chart x)) hr hSm (hFD _ hSm)).
pose M0 := M * (n.+1)%:R*K0^+2.
pose B0 := 2*M * (n.+1)%:R*K0.
pose L0 := B0*L*3.
have hB0 : 0 <= B0 by rewrite /B0 !mulr_ge0 ?ler0n.
exists M0,L0; split; first by rewrite /M0 !mulr_ge0 ?ler0n ?sqr_ge0.
split; first by rewrite /L0 !mulr_ge0 ?ler0n.
split.
- move=> x hx.
  exact: (@giusti_8_5_transformed_constant_form_bound R n.+1 k A M hM hA (D (chart x)) K0 hK0 (hKD x hx)).
split.
- move=> x y hx hy.
  have hh := @giusti_8_5_transformed_constant_form_difference R n.+1 k A M hM hA
    (D (chart y)) (D (chart x)) K0 hK0 (hKD y hy) (hKD x hx).
  apply: le_trans hh _.
  rewrite lee_fin.
  have hyC : (chart @` K) (chart y) by exists y.
  have hxC : (chart @` K) (chart x) by exists x.
  have hDxy := hLD (chart x) (chart y) hxC hyC.
  have hXY := @hLip y x (@hSmall y hy) (@hSmall x hx).
  rewrite !inner_metric_distanceE in hXY.
  have h := le_trans hDxy (@ler_wpM2l R L hL _ _ hXY).
  have eL : L0*NX (y-x) = B0*(L*(3*NX (y-x))) by rewrite /L0; ring.
  rewrite eL.
  exact: (@ler_wpM2l R B0 hB0 _ _ h).
move=> x hx v w.
have hSm := @giusti_8_5_smaller_strip_preserved R n r x (@hSmall x hx).
exact: (@giusti_8_5_spherical_transformed_legendre R n k r hr (chart x) (D (chart x))
  (hFD _ hSm) hSm A c (ltW hc) hRank v w).
Qed.
End BoundaryChartConstantCoefficient.
