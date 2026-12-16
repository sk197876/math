(** Menne (2010), proof of Lemma 3.11, p. 384. Once the outer
    radius equals the sum of the offset and target radii, take
    it to one by homothety. This preserves the two dimensionless
    mass bounds and gives an explicit lower bound for the new
    target radius. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP EuclideanBallVolume RealPower MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifoldSimilarity AllardVarifoldBlowup AllardFirstVariationFunctional.
From Menne2010 Require Import MultilayerStatements MultilayerHomothety MultilayerRescaledSmallness
  MultilayerRadiusNormalisation MultilayerOffsetSimilarity MultilayerTiltMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerNormaliseOffsetCounterexample.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation B x p := (@metric_open_ball R X x p).
Local Notation U F p := (\bigcup_(x in [set` F]) B x p).
Variables (F : {fset X}) (T : projection_grassmann R n k.+1) (V : set GB -> \bar R) (f : X -> X).
Variables (M C s epsilon r d t : R).
Local Notation P := (set_val T : Hom E E).
Local Notation cone x z p := (@menne_cone_part R k.+1 l T s x z p).
Local Notation W F f p := (\bigcup_(x in [set` F]) cone x (f x) p).
Local Notation mu := (varifold_weight V).
Local Notation variation := (total_first_variation V).
Local Notation tilt := (menne_tilt_measure T V).
Local Notation power := (1-k.+1%:R^-1).

Theorem menne_3_11_rescale_offset_counterexample :
  0 <= M -> 0 <= epsilon -> 0 <= d -> 0 < t -> d <= M*t -> r = d+t ->
  is_integral_varifold V -> (V setT <= (M*omega*r^+k.+1)%:E)%E ->
  (forall x y, x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x)) ->
  (forall x y, x \in F -> y \in F -> N (P (f y-f x)) <= s*N (f y-f x)) ->
  (forall x, x \in F -> N (f x-x) <= d /\ P (f x-x) = f x-x) ->
  (forall q, 0 < q <= r -> ((C*omega*q^+k.+1)%:E <= mu (U F q))%E) ->
  (forall x q, x \in F -> 0 < q < r -> menne_good_ball mu variation tilt epsilon x q) ->
  (mu (W F f t) <= (C*omega*t^+k.+1)%:E)%E ->
  let c := r^-1 in
  let h := @allard_similarity R n c 0 in
  let hinv := @allard_similarity_inverse R n c 0 in
  let F' := @menne_rescale_centres R n r F in
  let f' (x : X) := h (f (hinv x)) in
  let V' := @varifold_blowup R n k.+1 V 0 c in
  [ /\ #|`F'| = #|`F| /\ is_integral_varifold V' /\ (V' setT <= (M*omega)%:E)%E,
    0 <= c*d /\ (1+M)^-1 <= c*t /\ c*d+c*t = 1,
    [ /\ (forall x y, x \in F' -> y \in F' -> N (P (y-x)) <= s*N (y-x)),
      (forall x y, x \in F' -> y \in F' -> N (P (f' y-f' x)) <= s*N (f' y-f' x)) &
      forall x, x \in F' -> N (f' x-x) <= c*d /\ P (f' x-x) = f' x-x ],
    (forall q, 0 < q <= 1 -> ((C*omega*q^+k.+1)%:E <= varifold_weight V' (U F' q))%E) &
    (forall x, x \in F' ->
      (total_first_variation V' (B x 1) <= (epsilon*real_power (M*omega) power)%:E)%E /\
      (menne_tilt_measure T V' (B x 1) <= (epsilon*(M*omega))%:E)%E) /\
    (varifold_weight V' (W F' f' (c*t)) <= (C*omega*(c*t)^+k.+1)%:E)%E ].
Proof.
move=> M0 eps0 d0 t0 dt_M r_dt integral_V mass slopes slopes_f shifts lower small upper c h hinv F' f' V'.
have r0 : 0 < r by rewrite r_dt; exact: ltr_wpDl d0 t0.
have c0 : 0 < c by rewrite /c invr_gt0.
have inverse : cancel h hinv := @allard_similarityK R n c 0 c0.
have Momega0 : 0 <= M*omega := mulr_ge0 M0 (ltW (@euclidean_unit_ball_volumeE R k.+1).2).
have [integral_V' [mass_V' lower_V']] := @menne_3_6_rescale_comparison_bounds R n k.+1 r F V r0 M C
  integral_V mass lower.
have union_mass : (mu (U F r) <= (M*omega*r^+k.+1)%:E)%E.
  rewrite varifold_weightE; apply: le_trans _ mass.
  exact: (measure_mono (varifold_measure integral_V.1) (subsetT _)).
have small_V' := @menne_3_6_rescaled_smallness R k l F T V r r0 epsilon (M*omega)
  integral_V.1 eps0 Momega0 union_mass small.
have slopes_V' := @menne_3_6_rescaled_centres_slopes R k l F T r r0 s slopes.
have radii : c*d+c*t = 1 by rewrite -mulrDr -r_dt /c mulVf ?gt_eqF.
have target_lower : (1+M)^-1 <= c*t.
  have scaled_bound : c*d <= M*(c*t).
    by rewrite mulrCA; exact: (@ler_wpM2l R c (ltW c0) _ _ dt_M).
  have bound := @menne_3_11_positive_target_radius R M (c*d) (c*t) M0
    (mulr_ge0 (ltW c0) d0) (mulr_gt0 c0 t0) radii scaled_bound.
  by move: bound; rewrite addrC mul1r.
have at_image x : f' (h x) = h (f x) by rewrite /f' inverse.
have card_F' : #|`F'| = #|`F| := @menne_3_6_rescaled_centres_cardinal R k l F r r0.
split.
- exact: (conj card_F' (conj integral_V' mass_V')).
- split; first exact: mulr_ge0 (ltW c0) d0.
  by split.
- split; first exact: slopes_V'.
  + move=> x y /imfsetP[a Fa equal_a] /imfsetP[b Fb equal_b]; subst x y.
    rewrite !at_image (@allard_similarityB R n c 0 (f b) (f a)).
    rewrite -(hom_as_linearE P) linearZ hom_as_linearE !inner_normZ gtr0_norm //.
    by rewrite mulrCA ler_pM2l //; exact: slopes_f.
  + move=> x /imfsetP[a Fa equal]; subst x; rewrite at_image.
    have [bounded fixed] := shifts a Fa.
    exact: (@menne_3_11_offset_similarity R k.+1 l T c 0 c0 a (f a) d bounded fixed).
- exact: lower_V'.
- split; first exact: small_V'.
  rewrite (@menne_3_11_similarity_cone_union_weight R k.+1 l T s c 0 c0 V F f t integral_V.1).
  have cp0 : (0 <= (c^+k.+1)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
  have scaled := lee_wpmul2l cp0 upper.
  have factor : c^+k.+1*(C*omega*t^+k.+1) = C*omega*(c*t)^+k.+1.
    by rewrite exprMn; ring.
  by move: scaled; rewrite -EFinM factor.
Qed.

End MultilayerNormaliseOffsetCounterexample.
