(** Menne (2010), proof of Lemma 3.12(1)–(2), pp. 387–389.
    Make the outer radius one by similarity. The centre differences
    stay normal to the comparison plane, and the cone and closed-ball
    bounds scale with the dimension of the varifold. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP EuclideanBallVolume RealPower MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifoldSimilarity AllardVarifoldBlowup AllardFirstVariationFunctional.
From Menne2010 Require Import MultilayerStatements MultilayerHomothety MultilayerRescaledSmallness
  MultilayerRadiusNormalisation MultilayerOffsetSimilarity MultilayerTiltMeasure MultilayerHeightClosedMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHeightSimilarity.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation B x p := (@metric_open_ball R X x p).
Local Notation K x p := (@metric_closed_ball R X x p).
Local Notation U F p := (\bigcup_(x in [set` F]) B x p).
Local Notation W F p := (\bigcup_(x in [set` F]) K x p).
Variables (F : {fset X}) (T : projection_grassmann R n k.+1) (V : set GB -> \bar R) (zeta : E).
Variables (M C D s epsilon r d t : R).
Local Notation P := (set_val T : Hom E E).
Local Notation cone x z p := (@menne_cone_part R k.+1 l T s x z p).
Local Notation A F zeta t := (\bigcup_(x in [set` F]) cone x (x+zeta) t).
Local Notation mu := (varifold_weight V).
Local Notation variation := (total_first_variation V).
Local Notation tilt := (menne_tilt_measure T V).
Local Notation power := (1-k.+1%:R^-1).

Theorem menne_3_12_rescale_height_data :
  0 <= M -> 0 <= epsilon -> 0 <= d -> 0 < t -> d <= M*t -> r = d+t ->
  is_integral_varifold V -> (V setT <= (M*omega*r^+k.+1)%:E)%E ->
  (forall x y, x \in F -> y \in F -> P (y-x) = 0) -> N zeta <= d -> P zeta = zeta ->
  (forall q, 0 < q <= r -> ((C*omega*q^+k.+1)%:E <= mu (U F q))%E) ->
  (forall x q, x \in F -> 0 < q < r -> menne_good_ball mu variation tilt epsilon x q) ->
  (mu (A F zeta t) <= (D*omega*t^+k.+1)%:E)%E ->
  let c := r^-1 in
  let F' := @menne_rescale_centres R n r F in
  let V' := @varifold_blowup R n k.+1 V 0 c in
  [ /\ #|`F'| = #|`F| /\ is_integral_varifold V' /\ (V' setT <= (M*omega)%:E)%E,
    0 <= c*d /\ (1+M)^-1 <= c*t /\ c*d+c*t = 1,
    (forall x y, x \in F' -> y \in F' -> P (y-x) = 0) /\ N (c*:zeta) <= c*d /\ P (c*:zeta) = c*:zeta,
    (forall q, 0 < q <= 1 -> ((C*omega*q^+k.+1)%:E <= varifold_weight V' (U F' q))%E) &
    (forall x, x \in F' ->
      (total_first_variation V' (B x 1) <= (epsilon*real_power (M*omega) power)%:E)%E /\
      (menne_tilt_measure T V' (B x 1) <= (epsilon*(M*omega))%:E)%E) /\
    (varifold_weight V' (A F' (c*:zeta) (c*t)) <= (D*omega*(c*t)^+k.+1)%:E)%E /\
    forall p, varifold_weight V' (W F' (c * p)) = ((c^+k.+1)%:E*mu (W F p))%E ].
Proof.
move=> M0 eps0 d0 t0 dt_M r_dt integral_V mass fixed bound_zeta tangent_zeta lower small upper c F' V'.
have r0 : 0 < r by rewrite r_dt; exact: ltr_wpDl d0 t0.
have c0 : 0 < c by rewrite /c invr_gt0.
pose h := @allard_similarity R n c 0.
have Momega0 : 0 <= M*omega := mulr_ge0 M0 (ltW (@euclidean_unit_ball_volumeE R k.+1).2).
have [integral_V' [mass_V' lower_V']] := @menne_3_6_rescale_comparison_bounds R n k.+1 r F V r0 M C integral_V mass lower.
have union_mass : (mu (U F r) <= (M*omega*r^+k.+1)%:E)%E.
  rewrite varifold_weightE; apply: le_trans _ mass.
  exact: (measure_mono (varifold_measure integral_V.1) (subsetT _)).
have small_V' := @menne_3_6_rescaled_smallness R k l F T V r r0 epsilon (M*omega) integral_V.1 eps0 Momega0 union_mass small.
have radii : c*d+c*t = 1 by rewrite -mulrDr -r_dt /c mulVf ?gt_eqF.
have target_lower : (1+M)^-1 <= c*t.
  have scaled_bound : c*d <= M*(c*t).
    by rewrite mulrCA; exact: (@ler_wpM2l R c (ltW c0) _ _ dt_M).
  have estimate := @menne_3_11_positive_target_radius R M (c*d) (c*t) M0 (mulr_ge0 (ltW c0) d0)
    (mulr_gt0 c0 t0) radii scaled_bound.
  by move: estimate; rewrite addrC mul1r.
have card_F' : #|`F'| = #|`F| := @menne_3_6_rescaled_centres_cardinal R k l F r r0.
have fixed' x y : x \in F' -> y \in F' -> P (y-x) = 0.
  move=> /imfsetP[x0 Fx ->] /imfsetP[y0 Fy ->].
  rewrite (@allard_similarityB R n c 0 y0 x0) -(hom_as_linearE P) linearZ hom_as_linearE (fixed x0 y0 Fx Fy).
  exact: scaler0.
have zeta_bound : N (c*:zeta) <= c*d by rewrite inner_normZ gtr0_norm // ler_pM2l.
have zeta_tangent : P (c*:zeta) = c*:zeta by rewrite -(hom_as_linearE P) linearZ hom_as_linearE tangent_zeta.
have cone_preimage : h @^-1` A F' (c*:zeta) (c*t) = A F zeta t.
  have addition x : (h (x+zeta) : E) = h x+c*:zeta by rewrite /h /allard_similarity !subr0 scalerDr.
  apply/seteqP; split=> y.
  - move=> [x /imfsetP[z Fz ->] close]; exists z=> //.
    rewrite -addition in close.
    change ((h @^-1` cone (h z) (h (z+zeta)) (c*t)) y) in close.
    by rewrite (@menne_3_11_cone_similarity_preimage R k.+1 l T s c 0 c0 z (z+zeta) t) in close.
  - move=> [x Fx close]; exists (h x); first by apply/imfsetP; exists x.
    rewrite -addition.
    change ((h @^-1` cone (h x) (h (x+zeta)) (c*t)) y).
    by rewrite (@menne_3_11_cone_similarity_preimage R k.+1 l T s c 0 c0 x (x+zeta) t).
have scaled_weight A' : varifold_weight V' A' = ((c^+k.+1)%:E * mu (h @^-1` A'))%E.
  by rewrite /V' !varifold_weightE (@allard_blowup_similarity R n k.+1 c 0 c0 V integral_V.1).
have cone_bound : (varifold_weight V' (A F' (c*:zeta) (c*t)) <= (D*omega*(c*t)^+k.+1)%:E)%E.
  rewrite scaled_weight cone_preimage.
  have cp0 : (0 <= (c^+k.+1)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
  have scaled := lee_wpmul2l cp0 upper.
  have factor : c^+k.+1*(D*omega*t^+k.+1) = D*omega*(c*t)^+k.+1 by rewrite exprMn; ring.
  by move: scaled; rewrite -EFinM factor.
split.
- exact: (conj card_F' (conj integral_V' mass_V')).
- exact: (conj (mulr_ge0 (ltW c0) d0) (conj target_lower radii)).
- exact: (conj fixed' (conj zeta_bound zeta_tangent)).
- exact: lower_V'.
- split; first exact: small_V'.
  split; first exact: cone_bound.
  by move=> p; exact: (@menne_3_12_scaled_closed_mass R n k.+1 c F V p c0 integral_V.1).
Qed.

End MultilayerHeightSimilarity.
