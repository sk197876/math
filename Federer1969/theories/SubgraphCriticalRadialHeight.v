(** Federer (1969), 4.5.15, p. 511. The printed log-log height
    on Euclidean space, with value zero fixed at the origin. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal lra topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  InnerMetric InnerNormalization InnerNormDifferential RealNormUP NormMetric
  Hom NormDifferentialUP NormDifferentialLocal NormDifferentialChain NormHigherCurveDerivativeUP
  EuclideanLebesgueDimensions EuclideanNormClosedBalls EuclideanNoncenteredVitali
  EuclideanDistributionMeasureContext ApproximateDifferentialAffine MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MetricClosedBalls SubgraphCriticalLogProfile
  SubgraphCriticalProfileBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalRadialHeight.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation k := (@subgraph_critical_log_radius R).
Local Notation h := (@subgraph_critical_log_profile R).
Local Notation d := (@subgraph_critical_log_decay R).
Local Notation B := [set r : R^o | (0 < r < k)%R].
Local Notation A := [set x : X | (0 < N x < k)%R].
Local Notation mu := (@euclidean_lebesgue_measure R n).

(** Source for [subgraph_critical_height]: the example in
    Federer 4.5.15, p. 511. Assign zero at the unspecified point
    x=0, and use the exact zero branch for |x|>=k. *)
Definition subgraph_critical_height (x : X) : R :=
  if 0 < N x < k then h (N x) else 0.
Local Notation f := subgraph_critical_height.

(** Source for [subgraph_critical_gradient]: the vector associated
    with Df in the integral of Federer 4.5.15, p. 511. Use
    D|x|(v)=(x/|x|) dot v from 3.2.13, p. 250. *)
Definition subgraph_critical_gradient (x : X) : X :=
  if 0 < N x < k then (-d (N x)) *: inner_normalize ip x else 0.
Local Notation G := subgraph_critical_gradient.

(** Source for [subgraph_critical_height_positive_radius]: the
    original equality f(x)=h(|x|) for x≠0 in Federer 4.5.15,
    p. 511, including the zero branch of h. *)
Lemma subgraph_critical_height_positive_radius (x : X) :
  0 < N x -> f x = h (N x).
Proof.
move=> hx; rewrite /f hx /=; case: (ltP (N x) k)=> // hk.
by rewrite (subgraph_critical_log_profile_outer hk).
Qed.

(** Source for [subgraph_critical_height_nonnegative]: the height
    in Federer 4.5.15, p. 511, is positive on the punctured interior
    of its support ball. *)
Lemma subgraph_critical_height_nonnegative (x : X) : 0 <= f x.
Proof.
rewrite /f; case: ifP=> // hx.
exact: (ltW (@subgraph_critical_log_profile_positive R (N x) hx)).
Qed.

(** Source for [subgraph_critical_height_vanishes]: the support
    assertion in Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_height_vanishes (x : X) : k <= N x -> f x = 0.
Proof. by move=> hx; rewrite /f [N x < k]ltNge hx andbF. Qed.

(** Source for [subgraph_critical_height_compact_support]:
    the ball B(0,k) in Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_height_compact_support :
  exists K : set (real_norm_metric_space hN), compact K /\
    forall x, ~ K x -> f x = 0.
Proof.
exists (metric_closed_ball (0 : real_norm_metric_space hN) k); split.
  exact: euclidean_norm_closed_ball_compact.
rewrite euclidean_norm_closed_ballE=> x hx.
apply: subgraph_critical_height_vanishes.
rewrite ltW // ltNge; apply/negP=> hK.
apply: hx; by rewrite /= subr0.
Qed.

(** Source for [subgraph_critical_radial_band_interior]: the
    open differentiated branch in Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_radial_band_interior (x : X) : A x ->
  norm_domain_interior N A x.
Proof.
move=> /andP [hx hk].
exists (Num.min (N x) (k-N x)); split; first by rewrite lt_min hx subr_gt0.
move=> v; rewrite lt_min=> /andP [hv hvk].
have hTriangle := inner_norm_reverse_triangle ip (x+v) x.
have e : x+v-x = v by rewrite addrAC subrr add0r.
rewrite e ler_norml in hTriangle.
move/andP: hTriangle=> [hLo hHi].
apply/andP; split; lra.
Qed.

(** Source for [subgraph_critical_gradient_norm]: the radial
    derivative magnitude printed in Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_gradient_norm (x : X) :
  N (G x) = if 0 < N x < k then d (N x) else 0.
Proof.
rewrite /G; case: ifP=> [hx|_]; last exact: inner_norm0.
have hPos := (andP hx).1.
have hx0 : x != 0.
  by move: hPos; rewrite (@real_norm_positive R X N hN.1 hN.2).
by rewrite inner_normZ inner_normalize_norm // normrN
  (gtr0_norm (@subgraph_critical_log_decay_positive R (N x) hPos)) mulr1.
Qed.

(** Source for [subgraph_critical_height_differential]: the
    differential on 0<|x|<k in Federer 4.5.15, p. 511,
    using the norm differential of 3.2.13, p. 250. *)
Lemma subgraph_critical_height_differential (x : X) : A x ->
  has_norm_differential N abs A f x
    (hom_comp (@scalar_coefficient_linear_map R R^o (-d (N x)))
      (inner_norm_gradient ip x)).
Proof.
move=> hx.
have hx0 : x != 0.
  by have hPos := (andP hx).1; rewrite (@real_norm_positive R X N hN.1 hN.2) in hPos.
have hComp := @norm_differential_chain R X R^o R^o N abs abs hN hAbs hAbs
  setT B N h x _ _ (@inner_norm_differential R X _ ip x hx0)
  (@subgraph_critical_log_profile_differential R (N x) hx).
have hRestrict := @norm_differential_restrict R X R^o N abs _ A _ x _
  (fun y hy => conj Logic.I hy) (subgraph_critical_radial_band_interior hx) hComp.
apply: (@norm_differential_domain_agreement R X R^o N abs hN A _ _ x _ _ hRestrict).
by move=> y hy; rewrite /f hy.
Qed.
End SubgraphCriticalRadialHeight.

(** Source for [subgraph_critical_height_essentially_unbounded]:
    the closing assertion of Federer 4.5.15, p. 511. A punctured
    ball below each log-log level has positive Lebesgue measure. *)
Theorem subgraph_critical_height_essentially_unbounded (R : realType) n (M : R) :
  ~ measure_almost_everywhere (@euclidean_lebesgue_measure R n.+1)
    [set x : R_n R n.+1 | subgraph_critical_height x <= M].
Proof.
move=> hBound.
pose ip := @euclidean_inner_productP R n.+1.
pose X := inner_metric_space ip.
pose N := inner_norm ip.
pose Leb := @euclidean_lebesgue_measure R n.+1.
pose hLeb := euclidean_lebesgue_is_measure R n.+1.
have hM : 0 <= Num.max M 0 by rewrite le_max lexx orbT.
have [r [hr hR]] := @subgraph_critical_log_profile_unbounded R (Num.max M 0) hM.
have hHalf : 0 < r/2 by rewrite divr_gt0 // ltr0n.
have hSmall : r/2 < r by rewrite ltr_pdivrMr ?ltr0n //; lra.
pose K := metric_closed_ball (0 : X) (r/2).
have hK : (0 < Leb K)%E := @euclidean_closed_ball_positive R n.+1 0 (r/2) hHalf.
have hAE0 : measure_almost_everywhere Leb (~` [set (0 : X)]).
  by rewrite /measure_almost_everywhere setCK; exact: positive_euclidean_singleton_null.
have hBad := @measure_almost_everywhere_and R X Leb hLeb _ _ hAE0 hBound.
have hSub : K `<=` ~` ((~` [set (0 : X)]) `&`
    [set x : X | subgraph_critical_height x <= M]).
  move=> x hx [hx0 hxM].
  have hrx : 0 < N x.
    rewrite /N (@real_norm_positive R (R_n R n.+1) (inner_norm ip)
      (inner_norm_real_norm ip).1 (inner_norm_real_norm ip).2).
    apply/eqP=> he; apply: hx0; exact he.
  have hxK : N x <= r/2.
    by move: hx; rewrite /K /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
  have hxR : 0 < N x < r by rewrite hrx (le_lt_trans hxK hSmall).
  have hh := hR _ hxR.
  have hLe : M <= Num.max M 0 by rewrite le_max lexx.
  change (is_true (subgraph_critical_height x <= M)) in hxM.
  rewrite subgraph_critical_height_positive_radius // in hxM.
  by move: (lt_le_trans hh (le_trans hxM hLe)); rewrite ltxx.
have hZero := @measure_null_subset R X Leb hLeb K _ hSub hBad.
by rewrite hZero ltxx in hK.
Qed.
